/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope.Children
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Constants
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Body
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Placement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Layout
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Normal
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Reuse
import all QuantumAlg.Components.Classical.CounterDispatch.Scope.Record
import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Classical
import all QuantumAlg.Core.Execution.Classical.Composition.Record
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.State

/-!
# One supported complete record of actual preparation and paid EEA dispatch

The fixed record family is chosen before the modulus, environment or state.
It composes the real preparation record and the one real paid scope record.
The original modulus support is transported through the true preparation,
then used only to prove the reached child's unitary. Invalid or missing paths
remain part of the actual record; no runtime program is chosen from a modulus.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole.Scope

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution EncodedBit ClassicalRoutines
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {w : Nat}

/-- The actual paid dispatch record, fixed independently of its supported modulus. -/
private def scopedRecord (role : FoldPlacement.Role) (backwards : Bool)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit) :
    Store ctx → Store ctx ×
      (code (services := services) role backwards sameWires refs scratch).Path := by
  dsimp only [code]
  exact CounterDispatch.Scope.record (model := StoredBits.model services) (ctx := ctx)
    w refs.input (arms (services := services) role backwards sameWires refs scratch)
    (originalFramedRecords (services := services) role backwards sameWires refs scratch)

/-- The complete fixed preparation and dispatch record, independent of any supported modulus. -/
def preparedRecord (role : FoldPlacement.Role) (backwards : Bool)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit) :
    Store ctx → Store ctx ×
      ((Constants.prepare (model := StoredBits.model services) refs true).seq
        (code (services := services) role backwards sameWires refs scratch)).Path :=
  Circuit.sequenceStoreRecord
    (Constants.prepare (model := StoredBits.model services) refs true)
    (code (services := services) role backwards sameWires refs scratch)
    (fun store => Constants.prepareStep (model := StoredBits.model services) refs store true)
    (scopedRecord (services := services) role backwards sameWires refs scratch)

private def originalOperator (role : FoldPlacement.Role) (backwards : Bool)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (value : Fin (2 ^ (w + 1))) (nontrivial : 1 < value.val)
    (environment : OracleModel.empty.Interpretation) : UnitaryOperator ctx.register :=
  let original : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical
        (ControlledResidentFrame.encoding value.val.size).width).toQuantum := match role with
    | .normal => ControlledResidentNormal.program value.val nontrivial
    | .reuse => ControlledResidentReuse.forward value.val nontrivial
  let within : value.val.size ≤ w + 1 := Nat.size_le.mpr value.isLt
  let forward : UnitaryOperator ctx.register := (unitaryOfEqualWires
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
    ctx.quantumLayout sameWires (bankCore within original)).matrix environment
  if backwards then star forward else forward

private def preparedSupport (refs : Constants.Refs ctx (w + 1))
    (value : Fin (2 ^ (w + 1))) (store : Store ctx) : Prop :=
  ∃ before : Store ctx,
    store = (Constants.prepareStep (model := StoredBits.model services) refs before true).1 ∧
    (before.read refs.input).toNat = value.val

private lemma prepare_record_correct (refs : Constants.Refs ctx (w + 1))
    (allowed : Store ctx → Prop) (environment : (StoredBits.model services).Environment) :
    Circuit.HasStoreUnitaryRecordOn allowed
      (Constants.prepare (model := StoredBits.model services) refs true)
      (fun store => Constants.prepareStep (model := StoredBits.model services) refs store true)
      (fun _ => 1) environment := by
  apply Circuit.HasStoreUnitaryRecordOn.of_classical
  intro Reference History historyFinite state
  exact (Constants.prepare_execute refs environment Reference state true).trans
    (ExecutionState.executionState_mapClassical_congr _ rfl)

private lemma preparation_supported (refs : Constants.Refs ctx (w + 1))
    (separate : Constants.Separate refs) (value : Fin (2 ^ (w + 1))) (store : Store ctx)
    (fixed : (store.read refs.input).toNat = value.val) :
    let after := (Constants.prepareStep (model := StoredBits.model services) refs store true).1
    (after.read refs.input).toNat = value.val ∧
      preparedSupport (services := services) refs value after := by
  have retained := Constants.prepare_input (model := StoredBits.model services)
    refs separate store true
  exact ⟨(congrArg CShape.Value.toNat retained).trans fixed, ⟨store, rfl, fixed⟩⟩

private lemma scoped_record_correct (role : FoldPlacement.Role) (backwards : Bool)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)
    (separate : Constants.Separate refs) (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key)
    (value : Fin (2 ^ (w + 1))) (nontrivial : 1 < value.val)
    (environment : (StoredBits.model services).Environment) :
    Circuit.HasStoreUnitaryRecordOn
      (fun store => (store.read refs.input).toNat = value.val ∧
        preparedSupport (services := services) refs value store)
      (code (services := services) role backwards sameWires refs scratch)
      (scopedRecord (services := services) role backwards sameWires refs scratch)
      (fun _ => originalOperator role backwards sameWires value nontrivial environment.quantum)
      environment := by
  have children := originalFramedRecords_correct (services := services)
    role backwards sameWires refs scratch separate scratchInput scratchPlus scratchHalf
  exact CounterDispatch.Scope.code_hasStoreUnitaryRecordOn
    (model := StoredBits.model services) (ctx := ctx) w refs.input
    (arms (services := services) role backwards sameWires refs scratch)
    (originalFramedRecords (services := services) role backwards sameWires refs scratch)
    environment value (originalOperator role backwards sameWires value nontrivial
      environment.quantum) (preparedSupport (services := services) refs value)
    (fun index reached => by
      intro Reference History historyFinite state supported
      exact children value nontrivial environment Reference index reached state supported)

/-- The complete preparation and dispatch contract with its intrinsic operator fixed once. -/
private def PreparedContract (role : FoldPlacement.Role) (backwards : Bool)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit) : Prop :=
  ∀ (value : Fin (2 ^ (w + 1))) (nontrivial : 1 < value.val)
    (environment : (StoredBits.model services).Environment),
    Circuit.HasStoreUnitaryRecordOn (fun store => (store.read refs.input).toNat = value.val)
      ((Constants.prepare (model := StoredBits.model services) refs true).seq
        (code (services := services) role backwards sameWires refs scratch))
      (preparedRecord (services := services) role backwards sameWires refs scratch)
      (fun _ => originalOperator role backwards sameWires value nontrivial environment.quantum)
      environment

/-- The real preparation and scope have one modulus-independent complete record. -/
lemma prepared_hasStoreUnitaryRecordOn (role : FoldPlacement.Role) (backwards : Bool)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)
    (separate : Constants.Separate refs) (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key) :
    PreparedContract (services := services) role backwards sameWires refs scratch := by
  intro value nontrivial environment
  let expected := originalOperator role backwards sameWires value nontrivial environment.quantum
  let allowed := fun store : Store ctx => (store.read refs.input).toNat = value.val
  have combined := Circuit.HasStoreUnitaryRecordOn.seq
    (Constants.prepare (model := StoredBits.model services) refs true)
    (code (services := services) role backwards sameWires refs scratch)
    (fun store => Constants.prepareStep (model := StoredBits.model services) refs store true)
    (scopedRecord (services := services) role backwards sameWires refs scratch)
    (fun _ => 1) (fun _ => expected) environment allowed
    (fun store => allowed store ∧ preparedSupport (services := services) refs value store)
    (prepare_record_correct refs allowed environment)
    (scoped_record_correct role backwards sameWires refs scratch separate scratchInput
      scratchPlus scratchHalf value nontrivial environment)
    (fun store fixed => preparation_supported refs separate value store fixed)
  exact combined.congr_operator (fun _ _ => mul_one expected)

end

end Inversion.Runtime.Whole.Scope

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
