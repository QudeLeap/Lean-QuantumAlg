/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.PhaseRow.Budget
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Unlookup.Resources.PlacementTime
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.OneHot.Restoration
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.Events
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! # The original high selectors and unary pair retain their native resource bounds -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup

open Execution Execution.ClassicalWorkspace MaskParallel

noncomputable section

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

private lemma half_classicalCost (top : Bool)
    (path : (half (services := services) frame physical sameWires placement cells distinct
      measured temporary table top).Path) :
    classicalCost (half frame physical sameWires placement cells distinct measured temporary
      table top) path ≤ 2 ^ highRemaining * (2 ^ lowWidth * (2 * resultWidth + 1)) := by
  have bound := frame.high.circuitAt_weight_le physical sameWires
    (leaf (services := services) frame physical sameWires placement cells distinct measured
      temporary table top) Resource.Event.classicalOperationWeight _
    (fun index selected => FixedPhaseRow.classicalCost_le physical sameWires placement cells
      distinct measured temporary (table top index) (frame.high.stack ⟨highRemaining, by omega⟩)
      frame.lowWord (frame.highStack_lowWord _) lowWidth selected)
    (SelectorTrie.full highRemaining) 0 (by omega) 0 (by omega) path
  exact bound.trans_eq (by
    rw [SelectorTrie.full_leaves]
    simp only [SelectorFrame.hybridForkWeight, Resource.Event.classicalOperationWeight,
      Nat.mul_zero, Nat.add_zero, Nat.zero_add])

private lemma native_classicalZero
    (native : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum)
    (path : (SelectorFrame.placedCircuit (operations := BitWord.model) (services := services)
      physical sameWires native).Path) :
    classicalCost (SelectorFrame.placedCircuit physical sameWires native) path = 0 :=
  pureClassicalCost (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires native) path

/-- Every old XOR and AND is still present and no additional copying is used for phase flags. -/
lemma restoration_classicalCost_le
    (path : (restoration (services := services) frame physical sameWires placement cells distinct
      measured temporary table).Path) :
    classicalCost (restoration frame physical sameWires placement cells distinct measured temporary
      table) path ≤ 2 ^ (highRemaining + 1) * 2 ^ lowWidth * (2 * resultWidth + 1) := by
  unfold restoration phase flipTop at path ⊢
  obtain ⟨prepare, ⟨first, lower, second, upper⟩, undo⟩ := path
  repeat rw [classicalCost_seq]
  dsimp only [Prod.fst, Prod.snd]
  simp only [native_classicalZero, Nat.zero_add, Nat.add_zero]
  have lowerBound := half_classicalCost frame physical sameWires placement cells distinct
    measured temporary table false lower
  have upperBound := half_classicalCost frame physical sameWires placement cells distinct
    measured temporary table true upper
  have paired : 2 ^ (highRemaining + 1) * 2 ^ lowWidth * (2 * resultWidth + 1) =
      2 * (2 ^ highRemaining * (2 ^ lowWidth * (2 * resultWidth + 1))) := by
    rw [pow_succ]
    ring
  rw [paired]
  omega

private lemma pair_time (low high : Nat) :
    let unary := 2 ^ low + low
    let cost := 5 * (2 ^ high - 1) + 2 ^ high * (2 * low + 3)
    unary + ((1 + (cost + (1 + cost))) + unary) =
      2 * unary + ((2 * low + 8) * 2 ^ (high + 1) - 8) := by
  have positive := Nat.two_pow_pos high
  have paired : (2 * low + 8) * 2 ^ (high + 1) =
      2 * (5 * 2 ^ high + 2 ^ high * (2 * low + 3)) := by
    rw [pow_succ]
    ring
  dsimp only
  rw [paired]
  omega

/-- Two arbitrary measured selector halves share the same physical unary pair and top flips. -/
lemma restoration_time_of_halves
    (branches : Bool → Circuit (Model (services := services)) ctx ctx false)
    (bounded : ∀ top (path : (branches top).Path), (branches top).quantumTime path ≤
      5 * (2 ^ highRemaining - 1) + 2 ^ highRemaining * (2 * lowWidth + 3)) :
    let flip := flipTop (services := services) frame physical sameWires
    let pair := flip.seq ((branches false).seq (flip.seq (branches true)))
    let code := (SelectorFrame.placedCircuit physical sameWires
      (frame.low.program physical .empty)).seq (pair.seq
        (SelectorFrame.placedCircuit physical sameWires (frame.low.uncomputeProgram physical)))
    ∀ path : code.Path, code.quantumTime path ≤
      2 * (2 ^ lowWidth + lowWidth) + ((2 * lowWidth + 8) * 2 ^ (highRemaining + 1) - 8) := by
  intro flip pair code path
  obtain ⟨prepare, ⟨first, lower, second, upper⟩, undo⟩ := path
  have one (selected : flip.Path) : flip.quantumTime selected ≤ 1 := le_rfl
  have start := (RuntimeUnlookup.placed_quantumTime
    (services := services) physical sameWires (frame.low.program physical .empty)
    prepare).trans_le (frame.low.program_quantumTime_le physical .empty)
  have finish := (RuntimeUnlookup.placed_quantumTime
    (services := services) physical sameWires (frame.low.uncomputeProgram physical)
    undo).trans_le (frame.low.uncomputeProgram_quantumTime_le physical)
  have bound := Nat.add_le_add (one first)
    (Nat.add_le_add (bounded false lower) (Nat.add_le_add (one second) (bounded true upper)))
  exact (Nat.add_le_add start (Nat.add_le_add bound finish)).trans_eq
    (pair_time lowWidth highRemaining)

/-- The two native unary sequences and actual fixed parity obey the original quantum time. -/
lemma restoration_quantumTime_le
    (path : (restoration (services := services) frame physical sameWires placement cells distinct
      measured temporary table).Path) :
    (restoration frame physical sameWires placement cells distinct measured temporary
      table).quantumTime path ≤
      2 * (2 ^ lowWidth + lowWidth) + ((2 * lowWidth + 8) * 2 ^ (highRemaining + 1) - 8) :=
  restoration_time_of_halves frame physical sameWires
    (half frame physical sameWires placement cells distinct measured temporary table)
    (half_quantumTime_le frame physical sameWires placement cells distinct measured
      temporary table) path

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup
