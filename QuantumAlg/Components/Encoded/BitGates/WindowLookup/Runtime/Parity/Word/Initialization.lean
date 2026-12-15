/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Setup

/-! # One-time initialization establishes the invariant shared by both high-address halves -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Workspace

open Execution ClassicalWorkspace ClassicalRoutines.TerminalDecode ClassicalRoutines.Word
open ClassicalAlgorithms.TerminalDecode

noncomputable section

variable {extra : Nat} {inner : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (cells : Cells inner (shapes extra))

private lemma seed_read {s : CShape} (source : CInputRef inner s)
    (indices : List (Fin (passes extra))) (store : Store inner)
    (untouched : ∀ i ∈ indices, (slot cells (address i)).key ∉ source.storageKeys) :
    (seedRecord (services := services) cells indices store).1.read source = store.read source := by
  induction indices generalizing store with
  | nil => rfl
  | cons i rest ih =>
    rw [seedRecord, ih _ (fun j member => untouched j (List.mem_cons_of_mem i member))]
    exact PowerOfTwo.into_callerFrame (model := Model .empty services)
      (Registers.distance i) (slot cells (address i)) store source (untouched i List.mem_cons_self)

variable (distinct : cells.Distinct)

include distinct in
private lemma seed_value (indices : List (Fin (passes extra))) (store : Store inner)
    (i : Fin (passes extra))
    (present : i ∈ indices) :
    ((seedRecord (services := services) cells indices store).1.read
      (input cells (address i))).toNat = 2 ^ Registers.distance i := by
  induction indices generalizing store with
  | nil => contradiction
  | cons j rest ih =>
    rw [seedRecord]
    by_cases later : i ∈ rest
    · exact ih _ later
    obtain rfl := (List.mem_cons.mp present).resolve_right later
    have unchanged : ∀ k ∈ rest, (slot cells (address k)).key ∉
        (input cells (address i)).storageKeys := by
      intro k member
      apply avoids cells distinct
      intro equal
      have same : k = i := Fin.ext (Nat.add_right_cancel (congrArg Fin.val equal))
      exact later (same ▸ member)
    have small : Registers.distance i < (extra + 3) :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show i.val + 1 ≤ rounds (extra + 3) by
        rw [← passes_succ]
        omega)) (midpoint_lt (by omega))
    rw [seed_read cells _ rest _ unchanged]
    unfold input
    rw [PowerOfTwo.into_read (model := Model .empty services),
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) small)]

variable {outer : RuntimeCtx .quantum} (lift : Transport outer inner)
  (separate : cells.TransportSeparated lift) (measured : CInputRef outer (.bits (extra + 3)))

include distinct separate in
lemma setup_agrees {caller : Store outer} {store : Store inner}
    (reads : lift.ReadsAs caller store) :
    (regs cells).Agreement lift measured caller
      (setupRecord (services := services) cells (lift.liftInput measured) store).1 := by
  dsimp only [setupRecord, Circuit.sequenceStoreRecord]
  refine ⟨?_, ?_, ready cells distinct _ (fun i => seed_value cells distinct _ _ i
    (List.mem_finRange i))⟩
  · intro s source
    rw [seed_read cells _ _ _ (fun i _ => outside cells lift separate (address i) source),
      terminalDecode_fold_read_other (model := Model .empty services) _ _ _ _
        (outside cells lift separate (maskSlot extra) source)]
    exact reads source
  · have unchanged : ∀ i ∈ List.finRange (passes extra), (slot cells (address i)).key ∉
        (regs cells).mask.storageKeys := fun i _ =>
      avoids cells distinct (j := (maskSlot extra)) (by
        intro h
        have eq := congrArg Fin.val h
        simp [address, maskSlot] at eq)
    rw [seed_read cells _ _ _ unchanged]
    refine (decode_mask (model := Model .empty services) (lift.liftInput measured)
      (slot cells (maskSlot extra)) store
      (outside cells lift separate (maskSlot extra) measured)).trans ?_
    apply congrArg Nat.ofBits
    funext bit
    exact congrArg CShape.Value.toBool (reads (.bitsGet measured bit))

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Workspace
