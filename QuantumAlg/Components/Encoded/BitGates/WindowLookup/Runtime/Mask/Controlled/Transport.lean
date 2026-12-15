/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.PivotWord
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Pass.Matrix
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Propagation.ReverseLayer
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Propagation.Conjugation
import all QuantumAlg.Components.Encoded.BitGates.Controlled.Permutation.Parallel.Program

/-! # Normalize the selected actual masked unitary while retaining exact phase -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled

open Execution Execution.ClassicalWorkspace MaskParallel

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

private lemma inverse_matrix (onto : Function.Surjective encoding.encode)
    (physical : QubitLayout encoding.width) (layers : List (CnotLayer encoding))
    (environment : oracles.Interpretation) :
    (layerWordProgram physical oracles layers.reverse).matrix environment =
      (layerWordProgram physical oracles (inverseLayerWord layers)).matrix environment := by
  have first := layerWordProgram_realizes physical oracles layers.reverse environment
  have second := (layerWordProgram_realizes physical oracles
    (inverseLayerWord layers) environment).congrStep (reverseLayerWord_step layers.reverse)
  exact PermutationParallel.matrix_eq_of_realizes onto physical oracles _ _ _ environment
    first second

private lemma orderedForest_inversePhase {height : Nat} (forest : MaskTree.Forest encoding height) :
    orderedForestLayers forest false true = (parityFanInWord forest.layers).reverse := by
  unfold orderedForestLayers parityFanInWord
  simp only [ite_true, Bool.false_eq_true, ite_false,
    List.map_reverse, List.reverse_reverse]

private lemma orderedForest_phase {height : Nat} (forest : MaskTree.Forest encoding height) :
    orderedForestLayers forest true true = parityFanInWord forest.layers := by
  unfold orderedForestLayers parityFanInWord
  simp only [ite_true, List.map_reverse]

private lemma equalWires_seq_matrix (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (first second : UnitaryCircuit AlgorithmGate.model oracles physical.toQuantum)
    (environment : oracles.Interpretation) :
    (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (first.seq second)).matrix environment =
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires second).matrix
        environment *
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires first).matrix
        environment := by
  simp only [unitaryOfEqualWires_matrix, UnitaryCircuit.seq_matrix,
    UnitaryOperator.unitaryOperator_reindex_mul]

private lemma inverse_placed_matrix (onto : Function.Surjective encoding.encode)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layers : List (CnotLayer encoding)) (environment : oracles.Interpretation) :
    (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
      (layerWordProgram physical oracles layers.reverse)).matrix environment =
    (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
      (layerWordProgram physical oracles (inverseLayerWord layers))).matrix environment := by
  simp only [unitaryOfEqualWires_matrix, inverse_matrix onto physical layers environment]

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
  (height : Nat) (covered : width ≤ 2 ^ height)
  (environment : oracles.Interpretation) (store : Store ctx)

private abbrev forest := MaskTree.wordForest target (savedWord cells store) unique height covered

include onto matching in
/-- The actual chosen physical mask is the original CNOT conjugation for that same root. -/
lemma operator_cnot_selected (index : Fin width)
    (selected : MaskPair.firstPosition (flags cells) store = some index) :
    operator (services := services) physical sameWires placement cells distinct selector
        target.bit outside height false environment store =
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (conjugatedMaskProgram physical oracles
          (forest cells target unique height covered store).layers selector (target.bit index)
          (outside index))).matrix environment := by
  let layers := (forest cells target unique height covered store).layers
  unfold operator tailOperator
  rw [center_keeps_store, allocatedOperator_eq_forest placement cells distinct physical
    sameWires target matching unique height covered store false false,
    allocatedOperator_eq_forest placement cells distinct physical
      sameWires target matching unique height covered store true false,
    MaskPivot.operator_eq_first, selected]
  unfold conjugatedMaskProgram
  rw [equalWires_seq_matrix, equalWires_seq_matrix]
  simp only [orderedForestLayers, Bool.false_eq_true, ite_false, ite_true, MaskPivot.gate]
  exact congrArg (fun before : UnitaryOperator ctx.register =>
    (unitaryOfEqualWires _ _ sameWires (layerWordProgram physical oracles layers)).matrix
      environment *
      (unitaryOfEqualWires _ _ sameWires
        ((GateSpec.cnot selector (target.bit index) (outside index)).program physical
          oracles)).matrix
          environment * before) (inverse_placed_matrix onto physical sameWires layers environment)

include onto matching in
/-- The actual selected phase is the original transposed controlled-Z conjugation. -/
lemma operator_phase_selected (index : Fin width)
    (selected : MaskPair.firstPosition (flags cells) store = some index) :
    operator (services := services) physical sameWires placement cells distinct selector
        target.bit outside height true environment store =
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (conjugatedParityPhaseProgram physical oracles
          (parityFanInWord (forest cells target unique height covered store).layers)
          selector (target.bit index) (outside index))).matrix environment := by
  let layers := parityFanInWord (forest cells target unique height covered store).layers
  unfold operator tailOperator
  rw [center_keeps_store, allocatedOperator_eq_forest placement cells distinct physical
    sameWires target matching unique height covered store false true, orderedForest_inversePhase,
    allocatedOperator_eq_forest placement cells distinct physical sameWires target matching
      unique height covered store true true, orderedForest_phase,
    MaskPivot.operator_eq_first, selected]
  unfold conjugatedParityPhaseProgram
  rw [equalWires_seq_matrix, equalWires_seq_matrix]
  simp only [MaskPivot.gate, ite_true]
  exact congrArg (fun after : UnitaryOperator ctx.register =>
    after * (unitaryOfEqualWires _ _ sameWires
      (selector.controlledZ physical oracles (target.bit index)
        (outside index))).matrix environment *
       (unitaryOfEqualWires _ _ sameWires (layerWordProgram physical oracles layers)).matrix
         environment) (inverse_placed_matrix onto physical sameWires layers environment)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled
