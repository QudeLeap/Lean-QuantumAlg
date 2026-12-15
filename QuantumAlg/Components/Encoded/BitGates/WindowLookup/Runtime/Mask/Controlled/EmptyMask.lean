/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.Transport
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Phase.Word
import all QuantumAlg.Util.Nat.FixedWidth

/-! # An empty actual stored mask executes the complete identity on both passes -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled

open Execution Execution.ClassicalWorkspace MaskParallel

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

private def zeroWord (width : Nat) : Fin (2 ^ width) := ⟨0, Nat.two_pow_pos width⟩

private lemma savedWord_empty (cells : Cells ctx (Gate.ClassicalMask.copyShapes width))
    (store : Store ctx) (empty : MaskPair.firstPosition (flags cells) store = none) :
    savedWord cells store = zeroWord width := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have present : index ∈ MaskPair.leftPositions width := List.mem_ofFn.mpr ⟨index, rfl⟩
  unfold MaskPair.firstPosition at empty
  have unset := (List.find?_eq_none.mp empty) index present
  have inactive : (store.read (flags cells index)).toBool = false := by
    cases actual : (store.read (flags cells index)).toBool
    · rfl
    · exact (unset actual).elim
  rw [savedWord_testBit]
  have suffix : (zeroWord width).val.testBit index.val = false := by simp [zeroWord]
  rw [suffix]
  exact inactive

private lemma constantOneIndices_zero :
    EncodedBit.Word.constantOneIndices (zeroWord width) = [] := by
  simp [EncodedBit.Word.constantOneIndices, zeroWord]

private lemma sourceEdges_empty {height : Nat} (forest : MaskTree.Forest encoding height)
    (empty : forest.mask = []) (layer : CnotLayer encoding) (included : layer ∈ forest.layers) :
    layer.edges = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro edge present
  have control : edge.control.wire ∈ edge.support := by simp [CnotEdge.support]
  have source := forest.edge_supported layer included edge present edge.control.wire control
  simp only [empty, List.map_nil, List.not_mem_nil] at source

private lemma chosenEdges_empty {height : Nat} (forest : MaskTree.Forest encoding height)
    (empty : forest.mask = []) (backward transpose : Bool)
    (layer : CnotLayer encoding) (included : layer ∈ orderedForestLayers forest backward
      transpose) :
    layer.edges = [] := by
  have ordered : layer ∈ (if transpose then forest.layers.map CnotLayer.transpose
      else forest.layers) := by
    unfold orderedForestLayers at included
    cases backward
    · exact included
    · exact List.mem_reverse.mp included
  cases transpose
  · exact sourceEdges_empty forest empty layer ordered
  · obtain ⟨original, present, rfl⟩ := List.mem_map.mp ordered
    simp only [CnotLayer.transpose, sourceEdges_empty forest empty original present, List.map_nil]

private lemma sourceLayers_identity (physical : QubitLayout encoding.width)
    (environment : oracles.Interpretation) (layers : List (CnotLayer encoding))
    (empty : ∀ layer ∈ layers, layer.edges = []) :
    (layerWordProgram physical oracles layers).matrix environment = 1 := by
  rw [sourceWord_matrix, AddressedCnot.wordProgram_matrix]
  have none : (layers.flatMap fun layer => layer.edges.map (sourceEdge physical)) = [] := by
    induction layers with
    | nil => rfl
    | cons first rest ih =>
        rw [List.flatMap_cons, empty first List.mem_cons_self, List.map_nil, List.nil_append]
        exact ih (fun layer present => empty layer (List.mem_cons_of_mem _ present))
  rw [none]
  rfl

variable (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx width)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes width)) (distinct : cells.Distinct)
  (selector : EncodedBit encoding) (target : EncodedBit.Word encoding width)
  (outside : ∀ index, selector.wire ≠ (target.bit index).wire)
  (matching : ∀ index, (placement.layout.wire (placement.position index)).identity =
    (physical.toQuantum.wire (target.bit index).wire).identity)
  (unique : Function.Injective (fun index => (target.bit index).wire))
  (height : Nat) (covered : width ≤ 2 ^ height) (environment : oracles.Interpretation)
  (store : Store ctx) (empty : MaskPair.firstPosition (flags cells) store = none)

include sameWires unique covered matching empty in
private lemma empty_pass (backward transpose : Bool) :
    allocatedOperator (services := services) placement cells distinct height backward transpose
      environment store = 1 := by
  let selected := forest cells target unique height covered store
  have absent : selected.mask = [] := by
    unfold selected forest
    rw [MaskTree.wordForest_mask, savedWord_empty cells store empty, constantOneIndices_zero,
      List.map_nil]
  have actual := allocatedOperator_eq_forest (services := services)
    placement cells distinct physical
    sameWires target matching unique height covered store backward transpose environment
  refine actual.trans ?_
  have identity := sourceLayers_identity physical environment
    (orderedForestLayers selected backward transpose)
    (chosenEdges_empty selected absent backward transpose)
  rw [unitaryOfEqualWires_matrix, identity, UnitaryOperator.unitaryOperator_reindex_one]

include unique covered matching empty in
/-- A zero mask contributes no phase, no controlled X, and no stale target update. -/
lemma native_empty_matrix (phase : Bool) :
    operator (services := services) physical sameWires placement cells distinct selector target.bit
      outside height phase environment store = 1 := by
  unfold operator tailOperator
  rw [center_keeps_store, MaskPivot.operator_eq_first, empty]
  change _ * MaskPair.identityOperator (ctx := ctx) oracles environment * _ = _
  rw [empty_pass physical sameWires placement cells distinct target matching unique height
      covered environment store empty false phase,
    empty_pass physical sameWires placement cells distinct target matching unique height
      covered environment store empty true phase]
  simp only [MaskPair.identityOperator, UnitaryCircuit.identity_matrix, mul_one]

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled
