/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.Transport
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Phase.Word
import all QuantumAlg.Util.Nat.FixedWidth

/-! # Full dirty-target and parity-phase operator equality from the actual stored mask -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled

open Execution Execution.ClassicalWorkspace MaskParallel

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

private lemma matrix_eq_on_basis (onto : Function.Surjective encoding.encode)
    (physical : QubitLayout encoding.width)
    (first second : UnitaryCircuit AlgorithmGate.model oracles physical.toQuantum)
    (environment : oracles.Interpretation)
    (agrees : ∀ input : Data,
      first.applyVec environment
        (NormalizedVector.ket (R := physical.toQuantum.register)
          (physical.basisEquiv.symm (encoding.encode input))).vec =
      second.applyVec environment
        (NormalizedVector.ket (R := physical.toQuantum.register)
          (physical.basisEquiv.symm (encoding.encode input))).vec) :
    first.matrix environment = second.matrix environment := by
  apply Subtype.ext
  ext row column
  obtain ⟨input, encoded⟩ := onto (physical.basisEquiv column)
  have entry := congrArg (fun output => output row) (agrees input)
  change first.applyVec environment
      (NormalizedVector.ket (physical.basisEquiv.symm (encoding.encode input))).vec row =
    second.applyVec environment
      (NormalizedVector.ket (physical.basisEquiv.symm (encoding.encode input))).vec row at entry
  rw [UnitaryCircuit.applyVec, UnitaryOperator.applyVec, HilbertOperator.applyVec_ket,
    UnitaryCircuit.applyVec, UnitaryOperator.applyVec, HilbertOperator.applyVec_ket] at entry
  simpa only [encoded, Equiv.symm_apply_apply] using entry

private lemma placed_matrix_congr (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (first second : UnitaryCircuit AlgorithmGate.model oracles physical.toQuantum)
    (environment : oracles.Interpretation)
    (same : first.matrix environment = second.matrix environment) :
    (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires first).matrix environment =
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires second).matrix
        environment := by
  simp only [unitaryOfEqualWires_matrix, same]

variable (onto : Function.Surjective encoding.encode)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx width)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes width)) (distinct : cells.Distinct)
  (selector : EncodedBit encoding) (target : EncodedBit.Word encoding width)
  (outside : ∀ index, selector.wire ≠ (target.bit index).wire)
  (matching : ∀ index, (placement.layout.wire (placement.position index)).identity =
    (physical.toQuantum.wire (target.bit index).wire).identity)
  (unique : Function.Injective (fun index => (target.bit index).wire))
  (height : Nat) (covered : width ≤ 2 ^ height) (environment : oracles.Interpretation)
  (store : Store ctx)

private lemma actual_root (index : Fin width)
    (selected : MaskPair.firstPosition (flags cells) store = some index) :
    (forest cells target unique height covered store).representatives = [target.bit index] := by
  rw [representatives_eq_first cells target store unique height covered, selected]
  rfl

include onto matching covered in
/-- The full dirty-target XOR agrees with the original parallel mask from the same stored word. -/
lemma native_x_of_first (index : Fin width)
    (selected : MaskPair.firstPosition (flags cells) store = some index) :
    operator (services := services) physical sameWires placement cells distinct selector target.bit
        outside height false environment store =
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (wordMaskProgram physical oracles target unique selector outside (savedWord cells store)
          height)).matrix environment := by
  have exactCode := operator_cnot_selected (services := services) onto physical sameWires placement
    cells distinct selector target outside matching unique height covered environment store index
    selected
  refine exactCode.trans (placed_matrix_congr physical sameWires _ _ environment ?_)
  have pure := MaskTree.wordForest_conjugatedX_realizes target (savedWord cells store) unique
    covered selector (target.bit index) (outside index) outside
    (actual_root cells target unique height covered store index selected)
    physical oracles environment
  have before := wordMaskProgram_realizes physical oracles target unique selector outside
    (savedWord cells store) height covered environment
  exact PermutationParallel.matrix_eq_of_realizes onto physical oracles _ _ _ environment pure
    before

include onto matching covered in
/-- The original phase remains exact on the whole register, including inactive data coordinates. -/
lemma native_phase_of_first (index : Fin width)
    (selected : MaskPair.firstPosition (flags cells) store = some index) :
    operator (services := services) physical sameWires placement cells distinct selector target.bit
        outside height true environment store =
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (wordMaskParityPhaseProgram physical oracles target unique selector outside
          (savedWord cells store) height)).matrix environment := by
  have exactCode := operator_phase_selected (services := services) onto physical sameWires placement
    cells distinct selector target outside matching unique height covered environment store index
    selected
  refine exactCode.trans (placed_matrix_congr physical sameWires _ _ environment ?_)
  apply matrix_eq_on_basis onto physical _ _ environment
  intro input
  exact (MaskTree.wordForest_conjugatedPhase_applyVec target (savedWord cells store) unique covered
    selector (target.bit index) (outside index) outside
    (actual_root cells target unique height covered store index selected)
    physical oracles environment input).trans
      (wordMaskParityPhaseProgram_applyVec physical oracles target unique selector outside
        (savedWord cells store) height covered environment input).symm

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled
