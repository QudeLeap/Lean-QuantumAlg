/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Sampling.Failure.Boundary
import all QuantumAlg.Core.Execution.Retained.Composition

/-! # The real optional result write reports the original accepted latch -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native

local instance {Alpha : Type} : DecidableEq Alpha := Classical.decEq Alpha

variable {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat}
  {services : ClassicalOracleModel} (ports : VerificationPorts ctx w scalarWidth)

private abbrev checkedOutputRead :
    CInputRef (retryOutputContext ctx scalarWidth) (retryOutputShape scalarWidth) :=
  .storage (retryOutputRef ctx scalarWidth).toCStorageRef

private abbrev checkedOutputOp :
    ClassicalOp (.product .bit (.unsignedWord (scalarWidth + 4))) (retryOutputShape scalarWidth)
      (retryOutputContext ctx scalarWidth) (retryOutputContext ctx scalarWidth) :=
  let key := ctx.canonicalFreshKey
  let shape := retryOutputShape scalarWidth
  let lift {form : CShape} (source : CInputRef ctx form) :=
    source.underRetained key shape ctx.canonicalFreshKey_fresh
  .packOption (retryOutputContext ctx scalarWidth)
    (.product (lift (.storage ports.accepted.toCStorageRef))
      (lift (.storage ports.candidate.toCStorageRef))) (retryOutputRef ctx scalarWidth)

private abbrev checkedOutputBody : Circuit (StoredWordInput.model services)
    (retryOutputContext ctx scalarWidth) (retryOutputContext ctx scalarWidth) :=
  BitWord.instruction (execution := StoredWordInput.model services) (checkedOutputOp ports)

private abbrev checkedOutputPush (store : Store ctx) : Store (retryOutputContext ctx scalarWidth) :=
  store.pushRetained ctx.canonicalFreshKey (retryOutputShape scalarWidth)
    ctx.canonicalFreshKey_fresh

private abbrev checkedOutputStep (store : Store ctx) :=
  BitWord.instructionStep (execution := StoredWordInput.model services) (checkedOutputOp ports)
    (checkedOutputPush (scalarWidth := scalarWidth) store)

private lemma checkedOutputStep_read (before : Store ctx) :
    (checkedOutputStep (services := services) ports before).1.read
      (checkedOutputRead (scalarWidth := scalarWidth)) =
    CShape.packOption (.product (before.read (.storage ports.accepted.toCStorageRef))
      (before.read (.storage ports.candidate.toCStorageRef))) := by
  let shape := retryOutputShape scalarWidth
  let entered := checkedOutputPush (scalarWidth := scalarWidth) before
  have actual := Store.read_applyOp_output entered (checkedOutputOp ports)
  change (checkedOutputStep (services := services) ports before).1.read
    (checkedOutputRead (scalarWidth := scalarWidth)) = CShape.packOption (.product
      (entered.read ((CInputRef.storage ports.accepted.toCStorageRef).underRetained
        ctx.canonicalFreshKey shape ctx.canonicalFreshKey_fresh))
      (entered.read ((CInputRef.storage ports.candidate.toCStorageRef).underRetained
        ctx.canonicalFreshKey shape ctx.canonicalFreshKey_fresh))) at actual
  simpa only [entered, checkedOutputPush, shape, Store.read_pushRetained_underRetained] using actual

private lemma packCheckedOutput_execute
    (environment : (StoredWordInput.model services).Environment) {R : Register}
    {H : Type} [Fintype H] (state : State ctx R (services.HiddenState × H)) :
    (packCheckedOutput services ports).execute environment R state =
      state.mapClassical (fun entry =>
        let next := checkedOutputStep (services := services) ports entry.1
        (next.1, (entry.2.1, (entry.2.2, ((), next.2))))) := by
  let step (entry : Store (retryOutputContext ctx scalarWidth) × services.HiddenState) :=
    let next := BitWord.instructionStep (execution := StoredWordInput.model services)
      (checkedOutputOp ports) entry.1
    ((next.1, entry.2), next.2)
  exact Circuit.execute_retain_seq_mapClassical (model := StoredWordInput.model services)
    ctx ctx.canonicalFreshKey
    (retryOutputShape scalarWidth) ctx.canonicalFreshKey_fresh (checkedOutputBody ports)
    environment step (by
      intro Reference History _ before
      exact BitWord.bitWord_instruction_execute (checkedOutputOp ports) environment before) R state

private lemma checkedOutputStep_none (before : Store ctx) :
    (checkedOutputStep (services := services) ports before).1.read
      (checkedOutputRead (scalarWidth := scalarWidth)) = .optionNone ↔
        (before.read (.storage ports.accepted.toCStorageRef)).toBool = false := by
  rw [checkedOutputStep_read ports]
  exact packOption_none_iff _ _

private lemma map_none_weight {C D : Type} [Fintype C] [Fintype D]
    {R : Register} {shape : CShape} (state : ExecutionState C R)
    (returned : ExecutionState D R) (move : C → D) {decision : DecidableEq D}
    (execution : returned = @ExecutionState.mapClassical C D _ _ R decision state move)
    (read : D → CShape.Value (.option shape)) (accepts : C → Bool)
    (agreement : ∀ entry, read (move entry) = .optionNone ↔ accepts entry = false) :
    returned.effectWeight
        (fun entry => if read entry = .optionNone then Effect.one R else Effect.zero R) =
      state.effectWeight
        (fun entry => if accepts entry = false then Effect.one R else Effect.zero R) := by
  rw [execution, ExecutionState.effectWeight_mapClassical_decision]
  apply congrArg state.effectWeight
  funext entry
  by_cases failed : accepts entry = false
  · simp only [ite_eq_left failed, ite_eq_left ((agreement entry).mpr failed)]
  · have absent : read (move entry) ≠ .optionNone :=
      fun equal => failed ((agreement entry).mp equal)
    simp only [ite_eq_right failed, ite_eq_right absent]

private lemma packCheckedOutput_none_weight
    (environment : (StoredWordInput.model services).Environment) {R : Register}
    {H : Type} [Fintype H] (state : State ctx R (services.HiddenState × H)) :
    ((packCheckedOutput services ports).execute environment R state).effectWeight
      (fun entry => if entry.1.read (checkedOutputRead (scalarWidth := scalarWidth)) = .optionNone
        then Effect.one _ else Effect.zero _) =
    state.effectWeight (fun entry => if (entry.1.read
      (.storage ports.accepted.toCStorageRef)).toBool = false then Effect.one _ else Effect.zero _)
      := by
  let move (entry : Store ctx × (services.HiddenState × H)) :=
    let next := checkedOutputStep (services := services) ports entry.1
    (next.1, (entry.2.1, (entry.2.2, ((), next.2))))
  let read (entry : Store (retryOutputContext ctx scalarWidth) ×
      (services.HiddenState × (H × (Unit × (checkedOutputBody
        (services := services) ports).Path)))) :=
    entry.1.read (checkedOutputRead (scalarWidth := scalarWidth))
  let accepts (entry : Store ctx × (services.HiddenState × H)) :=
    (entry.1.read (.storage ports.accepted.toCStorageRef)).toBool
  exact map_none_weight state _ move (packCheckedOutput_execute ports environment state)
    read accepts (fun entry => checkedOutputStep_none (services := services) ports entry.1)

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
