/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Restoration
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Resources
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Budget
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Classical.Lower

/-! # Seventeen paid operations for each selected address and no extra quantum depth -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase

open Execution ClassicalWorkspace Gate.ClassicalMask RuntimeParity.Word
open MaskParallel

noncomputable section

variable {extra : Nat} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {lowWidth highRemaining : Nat} {outer inner : RuntimeCtx .quantum}
  {services : ClassicalOracleModel} (regs : Registers extra inner) (lift : Transport outer inner)
  (frame : UnlookupFrame encoding (extra + 3) lowWidth highRemaining)
  (physical : QubitLayout encoding.width)
  (wires : physical.toQuantum.wires = inner.quantumLayout.wires)
  (placement : OwnedTarget inner (2 ^ lowWidth))
  (cells : Cells outer (copyShapes (2 ^ lowWidth))) (distinct : cells.Distinct)
  (temporary : CWriteRef outer .bit)
  (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) →
    CInputRef outer (.unsignedWord (extra + 3)))

private lemma half_classical (top : Bool)
    (path : (half (services := services) regs lift frame physical wires placement cells
      distinct temporary table top).Path) :
    classicalCost (half regs lift frame physical wires placement cells distinct temporary
      table top) path = 2 ^ highRemaining * (2 ^ lowWidth * (5 + 2 * passes extra)) := by
  let leaves := leaf (services := services) regs lift frame physical wires placement cells
    distinct temporary table top
  have each (i : Fin (2 ^ highRemaining)) (selected : (leaves i).Path) :
      classicalCost (leaves i) selected = 2 ^ lowWidth * (5 + 2 * passes extra) :=
    classicalCost_eq regs lift physical wires placement cells distinct temporary
      (table top i) (frame.high.stack ⟨highRemaining, by omega⟩)
      frame.lowWord (frame.highStack_lowWord _) lowWidth selected
  have lower := frame.high.circuitAt_leaf_weight_le physical wires leaves
    Resource.Event.classicalOperationWeight _ (fun i p => (each i p).ge)
    (SelectorTrie.full highRemaining) 0 (by omega) 0 (by omega) path
  have upper := frame.high.circuitAt_weight_le physical wires leaves
    Resource.Event.classicalOperationWeight _ (fun i p => (each i p).le)
    (SelectorTrie.full highRemaining) 0 (by omega) 0 (by omega) path
  rw [SelectorTrie.full_leaves] at lower
  refine le_antisymm (upper.trans_eq ?_) lower
  rw [SelectorTrie.full_leaves]
  simp only [SelectorFrame.hybridForkWeight, Resource.Event.classicalOperationWeight,
    Nat.mul_zero, Nat.add_zero, Nat.zero_add]

lemma restoration_classical
    (path : (restoration (services := services) regs lift frame physical wires placement cells
      distinct temporary table).Path) :
    classicalCost (restoration regs lift frame physical wires placement cells distinct
      temporary table) path = 2 ^ (highRemaining + 1) * 2 ^ lowWidth * (5 + 2 * passes extra) := by
  unfold restoration halves flipTop at path ⊢
  obtain ⟨prepare, ⟨first, lower, second, upper⟩, undo⟩ := path
  repeat rw [classicalCost_seq]
  dsimp only [Prod.fst, Prod.snd]
  simp only [FixedUnlookup.native_classicalZero, half_classical, Nat.zero_add, Nat.add_zero]
  rw [pow_succ]
  ring

private lemma half_quantumTime (top : Bool)
    (path : (half (services := services) regs lift frame physical wires placement cells
      distinct temporary table top).Path) :
    (half regs lift frame physical wires placement cells distinct temporary table top).depth
      Resource.Event.quantumDuration path ≤
        5 * (2 ^ highRemaining - 1) + 2 ^ highRemaining * (2 * lowWidth + 3) := by
  have bound := frame.high.circuitAt_quantumTime_le physical wires
    (leaf (services := services) regs lift frame physical wires placement cells distinct
      temporary table top) (2 * lowWidth + 3)
    (fun i selected => quantumTime_le regs lift physical wires placement cells distinct temporary
      (table top i) (frame.high.stack ⟨highRemaining, by omega⟩) frame.lowWord
      (frame.highStack_lowWord _) lowWidth selected)
    (SelectorTrie.full highRemaining) 0 (by omega) 0 (by omega) path
  exact bound.trans_eq (by rw [SelectorTrie.full_forks, SelectorTrie.full_leaves])

lemma restoration_quantumTime_le
    (path : (restoration (services := services) regs lift frame physical wires placement cells
      distinct temporary table).Path) :
    (restoration regs lift frame physical wires placement cells distinct temporary
      table).quantumTime path ≤
      2 * (2 ^ lowWidth + lowWidth) + ((2 * lowWidth + 8) * 2 ^ (highRemaining + 1) - 8) :=
  FixedUnlookup.restoration_time_of_halves frame physical wires
    (half regs lift frame physical wires placement cells distinct temporary table)
    (half_quantumTime regs lift frame physical wires placement cells distinct temporary
      table) path

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase
