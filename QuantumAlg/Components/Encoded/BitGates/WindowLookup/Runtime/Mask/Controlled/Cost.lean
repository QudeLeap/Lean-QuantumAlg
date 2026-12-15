/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Classical.Cost
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Pass

/-! # Complete controlled masks charge the actual copied source bits exactly once -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

namespace MaskParallel

private lemma placedLayer_classicalCost (groups : List IntervalGroup)
    (unique : ((selectedEntries groups).map RuntimeEntry.key).Nodup)
    (present : selectedEntries groups ⊆ ctx.entries)
    (path : (placedLayer (oracles := oracles) (services :=
      services) groups unique present).code.Path) :
    classicalCost (placedLayer (oracles := oracles) (services :=
      services) groups unique present).code
      path = 0 := by
  exact Tree.classicalCost_zero (groupedTree groups unique present) services path

private lemma Layout.layer_classicalCost (layout : Layout ctx) (width : Nat) (transpose : Bool)
    (path : (layout.layer (oracles := oracles) (services := services) width transpose).code.Path) :
    classicalCost (layout.layer (oracles := oracles) (services := services) width transpose).code
      path = 0 := by
  cases transpose
  · exact placedLayer_classicalCost _ _ _ path
  · exact placedLayer_classicalCost _ _ _ path

private lemma Layout.layers_classicalCost (layout : Layout ctx) (height : Nat) (transpose : Bool)
    (layer : ParallelLayer ctx oracles services) (included : layer ∈ layout.layers transpose height)
    (path : layer.code.Path) : classicalCost layer.code path = 0 := by
  induction height generalizing layout with
  | zero => exact (List.not_mem_nil included).elim
  | succ height ih =>
      rw [Layout.layers, List.mem_cons] at included
      rcases included with rfl | later
      · exact layout.layer_classicalCost (2 ^ height) transpose path
      · exact ih (layout.descend (2 ^ height)) later

private lemma sequence_classicalCost (layers : List (ParallelLayer ctx oracles services))
    (every : ∀ layer ∈ layers, ∀ path, classicalCost layer.code path = 0)
    (path : (sequence layers).Path) : classicalCost (sequence layers) path = 0 := by
  induction layers with
  | nil => rfl
  | cons first rest ih =>
      change first.code.Path × (sequence rest).Path at path
      obtain ⟨selected, later⟩ := path
      exact (classicalCost_seq first.code (sequence rest) (selected, later)).trans
        (congrArg₂ Nat.add (every first (List.mem_cons_self) selected)
          (ih (fun layer present => every layer (List.mem_cons_of_mem _ present)) later))

private lemma pass_classicalCost (layout : Layout ctx) (height : Nat) (backward transpose : Bool)
    (path : (pass (oracles := oracles) (services := services) layout height backward
      transpose).Path) :
    classicalCost (pass layout height backward transpose) path = 0 := by
  apply sequence_classicalCost
  intro layer member actual
  apply layout.layers_classicalCost height transpose layer _ actual
  unfold orderedLayers at member
  cases backward
  · exact member
  · exact List.mem_reverse.mp member

lemma allocatedPass_classicalCost_zero {width : Nat}
    (target : Gate.ClassicalMask.OwnedTarget ctx width)
    (cells : Cells ctx (Gate.ClassicalMask.copyShapes width)) (distinct : cells.Distinct)
    (height : Nat) (backward transpose : Bool)
    (path : (allocatedPass (oracles := oracles) (services := services) target cells distinct
      height backward transpose).Path) :
    classicalCost (allocatedPass target cells distinct height backward transpose) path = 0 :=
  pass_classicalCost (Layout.fromAllocated target cells distinct) height backward transpose path

end MaskParallel

namespace MaskControlled

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx width)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes width)) (distinct : cells.Distinct)
  (selector : EncodedBit encoding) (target : Fin width → EncodedBit encoding)
  (outside : ∀ index, selector.wire ≠ (target index).wire) (height : Nat)

lemma controlled_classicalCost_zero (phase : Bool)
    (path : (controlled (oracles := oracles) (services := services) physical sameWires placement
      cells distinct selector target outside height phase).Path) :
    classicalCost (controlled physical sameWires placement cells distinct selector target outside
      height phase) path = 0 := by
  unfold controlled at path ⊢
  obtain ⟨before, center, after⟩ := path
  rw [classicalCost_seq, classicalCost_seq,
    MaskParallel.allocatedPass_classicalCost_zero,
    MaskPivot.classicalCost_zero, MaskParallel.allocatedPass_classicalCost_zero]

/-- All original packed bits are paid exactly once, even along an unused quantum branch. -/
lemma fromRow_classicalCost (source : CInputRef ctx (.unsignedWord width))
    (path : (fromRow (oracles := oracles) (services := services) physical sameWires placement
      cells distinct selector target outside height source).Path) :
    classicalCost (fromRow physical sameWires placement cells distinct selector target outside
      height source) path = width := by
  unfold fromRow at path ⊢
  obtain ⟨copied, controlledPath⟩ := path
  rw [classicalCost_seq, MaskLoad.code_classicalCost, controlled_classicalCost_zero, Nat.add_zero]

end MaskControlled

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
