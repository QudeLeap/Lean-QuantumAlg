/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.EncodedMatrix
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.EmptyMask
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.Row
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input

/-! # The fixed selected operator is the original word operator for the live input -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled

open Execution Execution.ClassicalWorkspace MaskParallel

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (onto : Function.Surjective encoding.encode)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx width)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes width)) (distinct : cells.Distinct)
  (selector : EncodedBit encoding) (target : EncodedBit.Word encoding width)
  (outside : ∀ index, selector.wire ≠ (target.bit index).wire)
  (matching : ∀ index, (placement.layout.wire (placement.position index)).identity =
    (physical.toQuantum.wire (target.bit index).wire).identity)
  (unique : Function.Injective (fun index => (target.bit index).wire))
  (height : Nat) (covered : width ≤ 2 ^ height)
  (environment : oracles.Interpretation) (store : Store ctx)

private def originalWord (phase : Bool) (constant : Fin (2 ^ width)) :
    UnitaryCircuit AlgorithmGate.model oracles physical.toQuantum :=
  if phase then wordMaskParityPhaseProgram physical oracles target unique selector outside
    constant height
  else wordMaskProgram physical oracles target unique selector outside constant height

private lemma originalWord_zero (phase : Bool) :
    originalWord (oracles := oracles) physical selector target outside unique height phase
      (zeroWord width) = .identity _ _ _ := by
  cases phase
  · change wordMaskProgram physical oracles target unique selector outside (zeroWord width)
        height = _
    unfold wordMaskProgram maskedXProgram
    rw [dite_eq_right (by rw [constantOneIndices_zero]; simp)]
  · change wordMaskParityPhaseProgram physical oracles target unique selector outside
        (zeroWord width) height = _
    unfold wordMaskParityPhaseProgram maskedParityPhaseProgram
    rw [dite_eq_right (by rw [constantOneIndices_zero]; simp)]

include onto matching covered in
/-- The original exactly selected physical matrix is preserved on all real stored masks. -/
lemma operator_eq_originalWord (phase : Bool) :
    operator (services := services) physical sameWires placement cells distinct selector target.bit
        outside height phase environment store =
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (originalWord physical selector target outside unique height phase
          (savedWord cells store))).matrix environment := by
  cases picked : MaskPair.firstPosition (flags cells) store with
  | none =>
      have equal := native_empty_matrix (services := services) physical sameWires placement cells
        distinct selector target outside matching unique height covered environment store picked
          phase
      refine equal.trans ?_
      rw [savedWord_empty cells store picked, originalWord_zero, unitaryOfEqualWires_matrix,
        UnitaryCircuit.identity_matrix, UnitaryOperator.unitaryOperator_reindex_one]
  | some index =>
      cases phase
      · exact native_x_of_first (services := services) onto physical sameWires placement cells
          distinct selector target outside matching unique height covered
          environment store index picked
      · exact native_phase_of_first (services := services) onto physical sameWires placement cells
          distinct selector target outside matching unique height covered environment store index
            picked

include distinct in
private lemma savedWord_row (source : CInputRef ctx (.unsignedWord width))
    (separate : ∀ index, (Gate.ClassicalMask.workspaceBit cells index).key ∉ source.storageKeys) :
    savedWord cells (MaskLoad.record (oracles := oracles) (services := services)
      source (Gate.ClassicalMask.workspaceBit cells) store).1 = wordEncoding (store.read source)
        := by
  have read := MaskLoad.record_read (oracles := oracles) (services := services) source
    (Gate.ClassicalMask.workspaceBit cells) (Gate.ClassicalMask.allocatedLeaves_copied_key_injective
      cells distinct) separate store
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  rw [savedWord_testBit]
  exact (read.2 index).trans (by
    cases store.read source
    rfl)

include onto matching covered in
/-- The charged copy does not change the lookup row value or any native amplitudes. -/
lemma fromRowOperator_eq_original (source : CInputRef ctx (.unsignedWord width))
    (separate : ∀ index, (Gate.ClassicalMask.workspaceBit cells index).key ∉ source.storageKeys) :
    fromRowOperator (services := services) physical sameWires placement cells distinct selector
        target.bit outside height source environment store =
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (wordMaskProgram physical oracles target unique selector outside
          (wordEncoding (store.read source)) height)).matrix environment := by
  unfold fromRowOperator
  rw [operator_eq_originalWord onto physical sameWires placement cells distinct selector target
      outside matching unique height covered environment _ false,
    savedWord_row (oracles := oracles) (services := services) cells distinct store source separate]
  rfl

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled
