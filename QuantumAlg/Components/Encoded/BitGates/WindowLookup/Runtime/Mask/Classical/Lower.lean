/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Cost
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Budget
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Classical.Leaves

/-! # The paid classical copies and parity rows of the fixed table -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

open Execution Execution.ClassicalWorkspace

noncomputable section

namespace FixedLookup

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx wordWidth)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes wordWidth)) (distinct : cells.Distinct)
  (height : Nat)

private lemma copyCount_le_half_classicalCost (top : Bool)
    (path : (half (oracles := oracles) (services := services) source frame target physical
      sameWires placement cells distinct height top).Path) :
    2 ^ addressWidth * wordWidth ≤
      classicalCost (half source frame target physical sameWires placement cells distinct height
        top) path := by
  have lower := frame.circuitAt_leaf_weight_le physical sameWires
    (leaf (oracles := oracles) (services := services)
      source frame target physical sameWires placement cells distinct height top)
    Resource.Event.classicalOperationWeight wordWidth
    (fun label selected => (MaskControlled.fromRow_classicalCost physical sameWires placement
      cells distinct (frame.stack ⟨addressWidth, by omega⟩) target.word.bit
      (fun bit => Ne.symm (target.outsideStack bit _)) height
      (.vectorGet source (index top label)) selected).ge)
    (SelectorTrie.prune addressWidth (fun _ => true)) 0 (by omega) 0 (by omega) path
  have leaves : (SelectorTrie.prune addressWidth (fun _ => true)).leaves = 2 ^ addressWidth :=
    (congrArg (fun tree : SelectorTrie addressWidth => tree.leaves)
      (SelectorTrie.prune_true addressWidth)).trans (SelectorTrie.full_leaves addressWidth)
  calc
    2 ^ addressWidth * wordWidth =
        (SelectorTrie.prune addressWidth (fun _ => true)).leaves * wordWidth :=
      congrArg (fun count : Nat => count * wordWidth) leaves.symm
    _ ≤ _ := lower

private lemma copyCount_le_code_classicalCost
    (path : (code (oracles := oracles) (services := services)
      source frame target physical sameWires placement cells distinct height).Path) :
    2 * 2 ^ addressWidth * wordWidth ≤
      classicalCost (code source frame target physical sameWires placement cells distinct height)
        path := by
  unfold code at path ⊢
  obtain ⟨first, lower, second, upper⟩ := path
  rw [classicalCost_seq, classicalCost_seq, classicalCost_seq]
  dsimp only [Prod.fst, Prod.snd]
  have lowerCost := copyCount_le_half_classicalCost source frame target physical sameWires
    placement cells distinct height false lower
  have upperCost := copyCount_le_half_classicalCost source frame target physical sameWires
    placement cells distinct height true upper
  rw [Nat.mul_assoc]
  omega

/-- Both complete lookup halves pay every copied bit through the actual lexical scope. -/
lemma copyCount_le_scopedCode_classicalCost
    (path : (scopedCode (oracles := oracles) (services := services) source frame target physical
      sameWires placement height).Path) :
    2 * 2 ^ addressWidth * wordWidth ≤
      ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        ((scopedCode source frame target physical sameWires placement height).resourcePool
          path) := by
  have lower := withCellsWithQuantumWiresFrom_property
    (model := Model (oracles := oracles) (services := services))
    (Transport.id ctx) rfl (Gate.ClassicalMask.copyShapes wordWidth)
    (scopedBody source frame target physical sameWires placement height)
    (fun _ _ circuit => ∀ selected : circuit.Path,
      2 * 2 ^ addressWidth * wordWidth ≤
        ResourcePool.weightedCount Resource.Event.classicalOperationWeight
          (circuit.resourcePool selected))
    (fun _ _ _ _ _ _ available => available)
    (by
      intro inner innerCells separated transport disjoint same extension selected
      exact copyCount_le_code_classicalCost (transport.liftInput source) frame target physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (placement.underPrefix extension) innerCells separated height selected)
  exact lower path

end FixedLookup

namespace FixedUnlookup

open MaskParallel

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {resultWidth lowWidth highRemaining : Nat}
  (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx (2 ^ lowWidth))
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes (2 ^ lowWidth))) (distinct : cells.Distinct)
  (measured : CInputRef ctx (.bits resultWidth)) (temporary : CWriteRef ctx .bit)
  (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) →
    CInputRef ctx (.unsignedWord resultWidth))

private lemma parityCount_le_leaf_classicalCost (top : Bool) (index : Fin (2 ^ highRemaining))
    (path : (leaf (services := services) frame physical sameWires placement cells distinct
      measured temporary table top index).Path) :
    2 ^ lowWidth * (2 * resultWidth + 1) ≤
      classicalCost (leaf frame physical sameWires placement cells distinct measured temporary
        table top index) path := by
  unfold leaf FixedPhaseRow.code at path ⊢
  obtain ⟨computed, correction⟩ := path
  rw [classicalCost_seq]
  dsimp only [Prod.fst, Prod.snd]
  rw [MaskControlled.controlled_classicalCost_zero, Nat.add_zero]
  have exactCost := RuntimeRow.rowProgram_classical_weight_eq measured
    (Gate.ClassicalMask.workspaceBit cells) temporary (table top index) (List.ofFn id) computed
  rw [List.length_ofFn] at exactCost
  exact exactCost.ge

private lemma parityCount_le_half_classicalCost (top : Bool)
    (path : (half (services := services) frame physical sameWires placement cells distinct
      measured temporary table top).Path) :
    2 ^ highRemaining * (2 ^ lowWidth * (2 * resultWidth + 1)) ≤
      classicalCost (half frame physical sameWires placement cells distinct measured temporary
        table top) path := by
  have lower := frame.high.circuitAt_leaf_weight_le physical sameWires
    (leaf (services := services) frame physical sameWires placement cells distinct measured
      temporary table top) Resource.Event.classicalOperationWeight _
    (fun index selected => parityCount_le_leaf_classicalCost frame physical sameWires placement
      cells distinct measured temporary table top index selected)
    (SelectorTrie.full highRemaining) 0 (by omega) 0 (by omega) path
  rw [SelectorTrie.full_leaves] at lower
  exact lower

/-- Each complete parity row contributes one clear and two operations per result bit. -/
lemma parityCount_le_restoration_classicalCost
    (path : (restoration (services := services) frame physical sameWires placement cells distinct
      measured temporary table).Path) :
    2 ^ (highRemaining + 1) * 2 ^ lowWidth * (2 * resultWidth + 1) ≤
      classicalCost (restoration frame physical sameWires placement cells distinct measured
        temporary table) path := by
  unfold restoration phase at path ⊢
  obtain ⟨prepare, ⟨first, lower, second, upper⟩, undo⟩ := path
  repeat rw [classicalCost_seq]
  dsimp only [Prod.fst, Prod.snd]
  have lowerCost := parityCount_le_half_classicalCost frame physical sameWires placement cells
    distinct measured temporary table false lower
  have upperCost := parityCount_le_half_classicalCost frame physical sameWires placement cells
    distinct measured temporary table true upper
  have paired : 2 ^ (highRemaining + 1) * 2 ^ lowWidth * (2 * resultWidth + 1) =
      2 * (2 ^ highRemaining * (2 ^ lowWidth * (2 * resultWidth + 1))) := by
    rw [pow_succ]
    ring
  rw [paired]
  omega

end FixedUnlookup

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
