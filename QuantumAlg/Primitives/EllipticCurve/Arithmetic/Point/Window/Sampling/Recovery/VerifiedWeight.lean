/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder.Acceptance
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Acceptance
import all QuantumAlg.Core.Execution.State.Effect
import all QuantumAlg.Core.Base.Gate.Effect.Bounds

/-! # The actual paid verification event contains the recoverable outcome weight -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native
open FiniteCyclicDLP.Canonical.Probability (SecretInput)
open QuantumFourierTransform.Semiclassical.Window

attribute [local instance] Classical.decEq Classical.propDecidable

/-- Read the final accepted bit written by the paid native group check. -/
def acceptedRead {ctx : RuntimeCtx .quantum} (accepted : CWriteRef ctx .bit)
    (store : Store ctx) : Bool :=
  (store.read (.storage accepted.toCStorageRef)).toBool

private lemma record_event_le_map_of_support
    {C D : Type} [Fintype C] [Fintype D] {R : Register}
    (state : ExecutionState C R) (update : C → D) (before : C → Bool) (after : D → Bool)
    (subset : ∀ value, 0 < (state.block value).mass → before value = true →
      after (update value) = true) :
    state.effectWeight (recordEventEffect R before) ≤
      (state.mapClassical update).effectWeight (recordEventEffect R after) := by
  rw [ExecutionState.effectWeight_mapClassical_decision]
  unfold ExecutionState.effectWeight
  apply Finset.sum_le_sum
  intro value _
  let left := recordEventEffect R before value
  let right := recordEventEffect R after (update value)
  change left.weight (state.block value) ≤ right.weight (state.block value)
  by_cases positive : 0 < (state.block value).mass
  · by_cases success : before value = true
    · have accepted := subset value positive success
      rw [show left = Effect.one R from ite_eq_left success,
        show right = Effect.one R from ite_eq_left accepted]
    · rw [show left = Effect.zero R from ite_eq_right success, Effect.weight_zero]
      exact right.weight_nonneg _
  · have zero : (state.block value).mass = 0 :=
      le_antisymm (le_of_not_gt positive) (state.block value).mass_nonneg
    exact ((left.weight_le_mass _).trans_eq zero).trans (right.weight_nonneg _)

/-- Verification consumes the very same retained paired outcomes in every supported block. -/
lemma recoverableOutcome_verified_weight
    {ctx : RuntimeCtx .quantum} {width scalarWidth : Nat} {services : ClassicalOracleModel}
    (witness : Input.Witness width scalarWidth)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (input : CInputRef ctx (Input.shape width scalarWidth))
    (results : BitPosition (scalarWidth + 4) → CWriteRef ctx (.finite 2))
    (inverseSuccess : CWriteRef ctx .bit)
    (candidate : CWriteRef ctx (.unsignedWord (scalarWidth + 4)))
    (reconstruction : CWriteRef ctx .bit) (scalarResult : CWriteRef ctx (PointShape width))
    (accepted : CWriteRef ctx .bit)
    (free : Nearest.storedCheckFree (model := StoredWordInput.model services)
      input inverseSuccess candidate reconstruction scalarResult accepted)
    (environment : (StoredWordInput.model services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      Input.valid witness (entry.1.read input)) :
    let verify := Nearest.recoverAndVerifyStored (model := StoredWordInput.model services) input
      (pairedRecoveryInput results) inverseSuccess candidate reconstruction scalarResult accepted
    state.effectWeight (fun entry =>
      recordEventEffect _ (recoverableOutcomeEvent secret.secret results) entry.1) ≤
      (verify.execute environment Reference state).effectWeight (fun entry =>
        recordEventEffect _ (acceptedRead accepted) entry.1) := by
  intro verify
  obtain ⟨record, execute, correct⟩ := Nearest.recoverAndVerifyStored_actualRecord
    (model := StoredWordInput.model services) (environment := environment) witness input
    (pairedRecoveryInput results) inverseSuccess candidate reconstruction scalarResult accepted free
  let Original := Store ctx × (services.HiddenState × History)
  let Returned := Store ctx × (services.HiddenState × (History × verify.Path))
  let readOutcome : Original → Bool := fun entry =>
    recoverableOutcomeEvent secret.secret results entry.1
  let readAccepted : Returned → Bool := fun entry => acceptedRead accepted entry.1
  let update : Original → Returned := fun entry =>
    let checked := record (entry.1, entry.2.1)
    (checked.1.1, (checked.1.2, (entry.2.2, checked.2)))
  have inclusion (entry : Original) (positive : 0 < (state.block entry).mass)
      (recoverable : readOutcome entry = true) : readAccepted (update entry) = true := by
    let spec := Nearest.storedRecoveryModulus witness
    have success := pairedRecoveryInput_sampleAccepted witness spec rfl secret results entry.1
      (of_decide_eq_true recoverable)
    exact (correct (entry.1, entry.2.1) (validInput entry positive)).mpr success
  have mapWeight := record_event_le_map_of_support state update readOutcome readAccepted inclusion
  have evaluated : verify.execute environment Reference state =
      @ExecutionState.mapClassical Original Returned _ _ _
        (Classical.decEq Returned) state update := by
    refine (execute Reference state).trans ?_
    exact ExecutionState.executionState_mapClassical_congr state rfl
  exact mapWeight.trans_eq (congrArg (fun output : ExecutionState Returned
    (ctx.register.prod Reference) =>
      output.effectWeight (recordEventEffect _ readAccepted)) evaluated.symm)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
