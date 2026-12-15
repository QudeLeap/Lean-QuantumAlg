/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Preparation
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Scoped
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Size
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Size
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Space

/-! # Storage and syntax of one word scope shared by both high selectors -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase

open Execution ClassicalWorkspace Gate.ClassicalMask RuntimeParity.Word

noncomputable section

variable {extra : Nat} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum}
  {lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (frame : UnlookupFrame encoding (extra + 3) lowWidth highRemaining)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : OwnedTarget ctx (2 ^ lowWidth))
  (cells : Cells ctx (copyShapes (2 ^ lowWidth))) (distinct : cells.Distinct)
  (measured : CInputRef ctx (.bits (extra + 3))) (temporary : CWriteRef ctx .bit)
  (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) →
    CInputRef ctx (.unsignedWord (extra + 3)))

def scratchSpace (extra : Nat) : SpacePool .quantum :=
  ((Workspace.shapes extra).map (SpacePool.ofShape (kind := .quantum))).sum

lemma scope_peak
    (path : (scopedRestore (services := services) frame physical sameWires placement cells
      distinct measured temporary table).Path) :
    (scopedRestore frame physical sameWires placement cells distinct measured temporary
      table).peakResidentSpace path ≤ scratchSpace extra + ctx.residentSpace := by
  have peak := withCellsWithQuantumWiresFrom_resident_le (model := Model .empty services)
    (Transport.id ctx) rfl (Workspace.shapes extra)
    (innerBody frame physical sameWires placement cells distinct measured temporary table) 0
    (by
      intro inner scratch _ lift _ same extension selected
      unfold innerBody prepared at selected ⊢
      rw [Circuit.peakResidentSpace_seq, Circuit.peakResidentSpace_embed, zero_add]
      exact SpacePool.max_le (Workspace.setup_resident scratch (lift.liftInput measured)
        selected.1) le_rfl) path
  exact peak.trans_eq (by rw [add_zero]; rfl)

/-- Lexical cells, decoding, divisor preparation, and two outer syntax nodes. -/
def setupSize (extra : Nat) : Nat :=
  6 * (extra + 3) + 8 * passes extra + 8

lemma scope_size :
    (scopedRestore (services := services) frame physical sameWires placement cells distinct
      measured temporary table).size =
      setupSize extra + (15 + (frame.low.program physical .empty).size +
        2 * storedHalfSize extra lowWidth highRemaining +
        (frame.low.uncomputeProgram physical).size) := by
  have stored := withCellsWithQuantumWiresFrom_size (model := Model .empty services)
    (Transport.id ctx) rfl (Workspace.shapes extra)
    (6 * (extra + 3) + 7 * passes extra + 5 + (15 + (frame.low.program physical .empty).size +
      2 * storedHalfSize extra lowWidth highRemaining + (frame.low.uncomputeProgram physical).size))
    (innerBody frame physical sameWires placement cells distinct measured temporary table)
    (by
      intro inner scratch _ lift _ same extension
      unfold innerBody prepared
      rw [Circuit.circuit_seq_size, Workspace.setup_size, Circuit.circuit_embed_size,
        restoration_size]
      omega)
  refine stored.trans ?_
  rw [Workspace.shapes, List.length_ofFn, setupSize]
  omega

/-- Savings per table address, before paying the preparation shared by both halves. -/
def addressSaving (extra : Nat) : Nat :=
  (4 + (extra + 3) * 4) - (10 + 4 * passes extra)

/-- Check the smallest selector first, so wide words need no address enumeration. -/
def affordable (extra lowWidth highRemaining : Nat) : Bool :=
  decide (setupSize extra ≤ 2 * addressSaving extra) ||
    decide (setupSize extra ≤ 2 * (2 ^ highRemaining * (2 ^ lowWidth * addressSaving extra)))

private lemma pass_bound (extra : Nat) : 2 * passes extra ≤ extra := by
  have small := midpoint_lt (w := extra + 3) (by omega)
  rw [← passes_succ, Nat.pow_succ] at small
  have positive := Nat.lt_two_pow_self (n := passes extra)
  omega

private lemma wide_budget (extra : Nat) (wide : 64 ≤ extra + 3) :
    setupSize extra ≤ 2 * addressSaving extra := by
  have small := midpoint_lt (w := extra + 3) (by omega)
  rw [← passes_succ] at small
  have estimate (n : Nat) (le : 6 ≤ n) : 8 * n + 10 ≤ 2 ^ (n + 1) := by
    induction n, le using Nat.le_induction with
    | base => decide
    | succ n _ ih =>
      rw [Nat.pow_succ _ (n + 1)]
      omega
  unfold setupSize addressSaving
  by_cases few : passes extra < 6
  · omega
  · have := estimate _ (Nat.le_of_not_gt few)
    omega

/-- Wide words recover the shared setup even for a single address bit. -/
lemma affordable_wide (wide : 64 ≤ extra + 3) :
    affordable extra lowWidth highRemaining = true := by
  simp only [affordable, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inl (wide_budget extra wide)

/-- With at least eight addresses the word implementation fits from width three. -/
lemma affordable_many (many : 2 ≤ highRemaining + lowWidth) :
    affordable extra lowWidth highRemaining = true := by
  simp only [affordable, Bool.or_eq_true, decide_eq_true_eq]
  right
  have enough : setupSize extra ≤ 2 * (4 * addressSaving extra) := by
    have := pass_bound extra
    unfold setupSize addressSaving
    omega
  apply enough.trans
  rw [← Nat.mul_assoc (2 ^ highRemaining), ← Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right Nat.zero_lt_two many))

private lemma saved (extra lowWidth highRemaining : Nat) :
    FixedUnlookup.storedHalfSize (extra + 3) lowWidth highRemaining =
      storedHalfSize extra lowWidth highRemaining +
        2 ^ highRemaining * (2 ^ lowWidth * addressSaving extra) := by
  have fits := pass_bound extra
  have balance : 4 + (extra + 3) * 4 =
      10 + 4 * passes extra + addressSaving extra := by
    unfold addressSaving
    omega
  unfold FixedUnlookup.storedHalfSize storedHalfSize
    FixedPhaseRow.storedPhaseRowSize storedSize
  rw [balance]
  ring

private lemma budget (ok : affordable extra lowWidth highRemaining = true) :
    setupSize extra ≤ 2 * (2 ^ highRemaining * (2 ^ lowWidth * addressSaving extra)) := by
  simp only [affordable, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with small | full
  · apply small.trans
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos lowWidth)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos highRemaining)))
  · exact full

lemma scope_size_le (ok : affordable extra lowWidth highRemaining = true) :
    (scopedRestore (services := services) frame physical sameWires placement cells distinct
      measured temporary table).size ≤
      (FixedUnlookup.restoration (services := services) frame physical sameWires placement cells
        distinct measured temporary table).size := by
  rw [scope_size, FixedUnlookup.restoration_size]
  rw [saved]
  have gain := budget ok
  omega

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase
