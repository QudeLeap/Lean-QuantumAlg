/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Pass
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.PhysicalWord
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Allocated
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.ViewPlacement

/-! # The original positioned pass follows its chronological selected physical layers -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

private abbrev Word := List (AddressedCnot ctx.quantumLayout)

private structure PlacedMaskLayer (oracles : OracleModel) (services : ClassicalOracleModel)
    (ctx : RuntimeCtx .quantum) where
  layer : ParallelLayer ctx oracles services
  selected : Store ctx → Word (ctx := ctx)
  same : ∀ environment store, layer.operator environment store =
    AddressedCnot.wordOperator environment (selected store)

private def recordLayer (groups : List IntervalGroup)
    (unique : ((selectedEntries groups).map RuntimeEntry.key).Nodup)
    (present : selectedEntries groups ⊆ ctx.entries) : PlacedMaskLayer oracles services ctx where
  layer := placedLayer groups unique present
  selected := layerSelectedWord groups unique present
  same := layerOperator_eq_selectedWord groups unique present

private def Layout.recordLayer (layout : Layout ctx) (width : Nat) (transpose : Bool) :
    PlacedMaskLayer oracles services ctx :=
  let groups := grouped width layout.intervals layout.bits layout.keys layout.identities
  let unique : ((selectedEntries groups).map RuntimeEntry.key).Nodup := by
    rw [grouped_entries]
    exact layout.keys
  let present : selectedEntries groups ⊆ ctx.entries := by
    rw [grouped_entries]
    exact layout.present
  if transpose then
    MaskParallel.recordLayer (groups.map IntervalGroup.transpose)
      (((groups_transpose_entries groups).map RuntimeEntry.key).nodup_iff.mpr unique)
      (fun _ member => present ((groups_transpose_entries groups).mem_iff.mp member))
  else
    MaskParallel.recordLayer groups unique present

private lemma Layout.recordLayer_layer (layout : Layout ctx) (width : Nat) (transpose : Bool) :
    (layout.recordLayer (oracles := oracles) (services := services) width transpose).layer =
      layout.layer width transpose := by
  unfold Layout.recordLayer Layout.layer
  dsimp only
  split <;> rfl

private def Layout.recordLayers (transpose : Bool) :
    Nat → Layout ctx → List (PlacedMaskLayer oracles services ctx)
  | 0, _ => []
  | height + 1, layout =>
      layout.recordLayer (2 ^ height) transpose :: Layout.recordLayers transpose height
        (layout.descend (2 ^ height))

private lemma Layout.recordLayers_layers (layout : Layout ctx) (height : Nat)
    (transpose : Bool) :
    (layout.recordLayers (oracles := oracles) (services := services) transpose height).map
      PlacedMaskLayer.layer = layout.layers transpose height := by
  induction height generalizing layout with
  | zero => rfl
  | succ height ih =>
      rw [Layout.recordLayers, List.map_cons, Layout.recordLayer_layer, ih, Layout.layers]

private lemma sequenceOperator_eq_word (layers : List (PlacedMaskLayer oracles services ctx))
    (environment : oracles.Interpretation) (store : Store ctx) :
    sequenceOperator environment store (layers.map PlacedMaskLayer.layer) =
      AddressedCnot.wordOperator environment (layers.flatMap fun layer => layer.selected store) :=
        by
  induction layers with
  | nil => exact UnitaryCircuit.identity_matrix environment
  | cons first rest ih =>
      rw [List.map_cons, List.flatMap_cons, sequenceOperator, AddressedCnot.wordOperator_append,
        ih, first.same]

private def Layout.orderedRecordedLayers (layout : Layout ctx) (height : Nat)
    (reverseOrder transpose : Bool) : List (PlacedMaskLayer oracles services ctx) :=
  if reverseOrder then (layout.recordLayers transpose height).reverse
  else layout.recordLayers transpose height

private lemma Layout.orderedRecordedLayers_layers (layout : Layout ctx) (height : Nat)
    (reverseOrder transpose : Bool) :
    (layout.orderedRecordedLayers (oracles := oracles) (services := services)
      height reverseOrder transpose).map PlacedMaskLayer.layer =
      orderedLayers layout height reverseOrder transpose := by
  unfold Layout.orderedRecordedLayers orderedLayers
  cases reverseOrder <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.map_reverse,
    Layout.recordLayers_layers]

/-- Follow the real time order through the exact resident interval selection at every level. -/
def passSelectedWord (layout : Layout ctx) (height : Nat) (reverseOrder transpose : Bool)
    (store : Store ctx) : Word (ctx := ctx) :=
  (layout.orderedRecordedLayers (oracles := oracles) (services := services)
    height reverseOrder transpose).flatMap fun layer => layer.selected store

/-- The complete placed operator factors into the chronological original physical CNOTs. -/
lemma passOperator_eq_word (layout : Layout ctx) (height : Nat) (reverseOrder transpose : Bool)
    (environment : oracles.Interpretation) (store : Store ctx) :
    passOperator (services := services) layout height reverseOrder transpose environment store =
      AddressedCnot.wordOperator environment
        (passSelectedWord (oracles := oracles) (services := services)
          layout height reverseOrder transpose store) := by
  unfold passOperator passSelectedWord
  rw [← Layout.orderedRecordedLayers_layers (oracles := oracles) (services := services)]
  exact sequenceOperator_eq_word _ environment store

private def AddressedCnot.wordProgram {count : Nat} {layout : QuantumLayout count}
    (oracles : OracleModel) :
    List (AddressedCnot layout) → UnitaryCircuit AlgorithmGate.model oracles layout
  | [] => .identity _ _ _
  | head :: tail =>
      (Gate.cnotAt layout oracles head.control head.target head.distinct
        head.controlQubit head.targetQubit).seq (wordProgram oracles tail)

private lemma AddressedCnot.wordProgram_matrix {count : Nat} {layout : QuantumLayout count}
    (environment : oracles.Interpretation) (edges : List (AddressedCnot layout)) :
    (wordProgram oracles edges).matrix environment = wordOperator environment edges := by
  induction edges with
  | nil => exact UnitaryCircuit.identity_matrix environment
  | cons gate rest ih =>
      rw [wordProgram, UnitaryCircuit.seq_matrix, ih]
      rfl

/-- Read the selected wire word through the same actual owned-slice Store view. -/
private def allocatedSelectedWord {width : Nat} (placement : Gate.ClassicalMask.OwnedTarget ctx
  width)
    (cells : ClassicalWorkspace.Cells ctx (Gate.ClassicalMask.copyShapes width))
    (distinct : cells.Distinct) (height : Nat) (reverseOrder transpose : Bool) (store : Store ctx) :
    List (AddressedCnot placement.slicedContext.quantumLayout) :=
  passSelectedWord (oracles := oracles) (services := services)
    (Layout.fromAllocated placement cells distinct) height reverseOrder transpose
    (placement.sliceView.store store)

/-- The real complete pass is the selected physical word on the original caller and spectators. -/
lemma allocatedOperator_eq_word {width : Nat} (placement : Gate.ClassicalMask.OwnedTarget ctx width)
    (cells : ClassicalWorkspace.Cells ctx (Gate.ClassicalMask.copyShapes width))
    (distinct : cells.Distinct) (height : Nat) (reverseOrder transpose : Bool)
    (environment : oracles.Interpretation) (store : Store ctx) :
    allocatedOperator (services := services) placement cells distinct height reverseOrder transpose
        environment store =
      (unitaryOfEqualWires placement.slicedContext.quantumLayout ctx.quantumLayout
        (placement.slicedContext.quantumLayout_wires.trans
          (placement.sliceView.quantumWires_eq.symm.trans ctx.quantumLayout_wires.symm))
        (AddressedCnot.wordProgram oracles
          (allocatedSelectedWord (oracles := oracles) (services := services)
            placement cells distinct
            height reverseOrder transpose store))).matrix environment := by
  unfold allocatedOperator allocatedSelectedWord
  rw [passOperator_eq_word, ← AddressedCnot.wordProgram_matrix]
  exact ownedView_liftUnitary_eq_equalWires placement.sliceView oracles _ environment

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
