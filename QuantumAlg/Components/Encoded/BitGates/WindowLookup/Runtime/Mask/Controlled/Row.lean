/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.Record
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-! # Complete native records with the real packed row materialized in separate cells -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx width)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes width)) (distinct : cells.Distinct)
  (selector : EncodedBit encoding) (target : Fin width → EncodedBit encoding)
  (outside : ∀ index, selector.wire ≠ (target index).wire) (height : Nat)
  (source : CInputRef ctx (.unsignedWord width))

private def copyCode :
    Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  MaskLoad.code source (Gate.ClassicalMask.workspaceBit cells)

private def selectedCode :
    Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  controlled physical sameWires placement cells distinct selector target outside height false

/-- The actual selected child receives the Store returned by the native copies. -/
def fromRowRecord (store : Store ctx) :
    Store ctx × (fromRow (oracles := oracles) (services := services)
      physical sameWires placement cells distinct selector target outside height source).Path :=
  Circuit.sequenceStoreRecord
    (copyCode (oracles := oracles) (services := services) cells source)
    (selectedCode (oracles := oracles) (services := services)
      physical sameWires placement cells distinct selector target outside height)
    (MaskLoad.record source (Gate.ClassicalMask.workspaceBit cells))
    (record physical sameWires placement cells distinct selector target outside height false) store

/-- Read all chosen flags from the actual Store produced by the charged copies. -/
def fromRowOperator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  operator (services := services) physical sameWires placement cells distinct selector target
    outside height false environment
    (MaskLoad.record (oracles := oracles) (services := services)
      source (Gate.ClassicalMask.workspaceBit cells) store).1

/-- The charged load and fixed mask preserve the real original history and Reference. -/
lemma fromRow_execute
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (fromRow physical sameWires placement cells distinct selector target outside height source)
      (fromRowRecord physical sameWires placement cells distinct selector target outside height
        source)
      (fromRowOperator (services := services) physical sameWires placement cells distinct
        selector target outside height source environment.quantum) environment Reference state := by
  classical
  unfold Circuit.ExecutesStoreUnitaryRecord
  change ((copyCode (oracles := oracles) (services := services) cells source).seq
    (selectedCode (oracles := oracles) (services := services) physical sameWires placement
      cells distinct selector target outside height)).execute environment Reference state = _
  rw [Circuit.execute_seq]
  unfold copyCode selectedCode
  rw [MaskLoad.execute_record]
  let copied := state.mapClassical (fun entry =>
    let result := MaskLoad.record (oracles := oracles) (services := services)
      source (Gate.ClassicalMask.workspaceBit cells) entry.1
    (result.1, (entry.2.1, (entry.2.2, result.2))))
  change ((controlled physical sameWires placement cells distinct selector target outside
    height false).execute environment Reference copied).mapHistory
      (fun history => (history.1, (history.2.1.1, (history.2.1.2, history.2.2)))) = _
  have operated := execute_record physical sameWires placement cells distinct selector target
    outside height false environment Reference copied
  unfold Circuit.ExecutesStoreUnitaryRecord at operated
  rw [operated]
  dsimp only [copied]
  rw [ExecutionState.applyUnitary_mapClassical]
  simp only [State.mapHistory, ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled
