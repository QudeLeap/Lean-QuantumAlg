/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Fiber.Powers

/-! # The actual chronological index orders complete original powers -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source
open QuantumAlg.Nat.FixedWidth.Window

noncomputable section

private lemma window_radix_covers_exponents (totalBits : Nat) :
    2 ^ totalBits ≤ (2 ^ 16) ^ Sampling.windowCount totalBits := by
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold Sampling.windowCount
  have remainder := Nat.mod_lt totalBits (by decide : 0 < 16)
  have divide := Nat.mod_add_div totalBits 16
  by_cases exactWidth : totalBits % 16 = 0
  · rw [Chronology.windowCount_of_remainder_zero exactWidth]
    omega
  · rw [Chronology.windowCount_of_remainder_ne_zero exactWidth]
    omega

private lemma prefix_multiplier_branch_map {A B : Type} {G : Type*} [Group G] (count : Nat)
    (select : B → Fin count → Bool) (addend : Fin count → G) (label : A → B)
    (branch : A) (reached : Nat) :
    ExceptionalOffsetAveraging.prefixMultiplier count (fun value => select (label value))
        addend branch reached =
      ExceptionalOffsetAveraging.prefixMultiplier count select addend (label branch)
        reached := rfl

private def branchWindowValues (bits : Nat) (pair : Fin (2 ^ bits) × Fin (2 ^ bits)) :
    Nat × Nat :=
  (pair.1.val, pair.2.val)

private def pairedWindowSelection (windows : Nat) (pair : Nat × Nat)
    (row : Fin (windows + windows)) : Bool :=
  ExceptionalOffsetAveraging.Window.selected (2 ^ 16) windows pair (Chronology.paired windows row)

private lemma original_window_selected_paired (bits : Nat) :
    originalWindowSelected bits = fun pair row =>
      pairedWindowSelection (Sampling.windowCount bits) (branchWindowValues bits pair) row := by
  funext pair row
  simp only [originalWindowSelected, pairedWindowSelection, branchWindowValues,
    Sampling.chronologicalIndex_row]

private def originalWindowAddendAt {G : Type*} [Group G] (bits : Nat)
    (base target : G) (values : Nat × Nat)
    (row : Fin (Sampling.windowCount bits + Sampling.windowCount bits)) : G :=
  ExceptionalOffsetAveraging.Window.addend (2 ^ 16) (Sampling.windowCount bits) base target⁻¹
    values (Sampling.chronologicalIndex bits row).row

private def pairedWindowAddendAt {G : Type*} [Group G] (bits : Nat)
    (base target : G) (values : Nat × Nat)
    (row : Fin (Sampling.windowCount bits + Sampling.windowCount bits)) : G :=
  ExceptionalOffsetAveraging.Window.addend (2 ^ 16) (Sampling.windowCount bits) base target⁻¹
    values (Chronology.paired (Sampling.windowCount bits) row)

private lemma original_window_addend_paired {G : Type*} [Group G]
    (bits : Nat) (base target : G) (values : Nat × Nat) :
    originalWindowAddendAt bits base target values = pairedWindowAddendAt bits base target values :=
  funext fun row =>
    congrArg (ExceptionalOffsetAveraging.Window.addend (2 ^ 16) (Sampling.windowCount bits)
      base target⁻¹ values) (Sampling.chronologicalIndex_row bits row)

private def chronological_complete_powers {G : Type*} [Group G] (bits : Nat)
    (base target : G) (branch : Fin (2 ^ bits) × Fin (2 ^ bits)) :=
  let windows := Sampling.windowCount bits
  let count := Nat.add windows windows
  let values := branchWindowValues bits
  let addend := pairedWindowAddendAt bits base target (values branch)
  let first := branch.1.isLt.trans_le (window_radix_covers_exponents bits)
  let second := branch.2.isLt.trans_le (window_radix_covers_exponents bits)
  let selection := original_window_selected_paired bits
  let addition := original_window_addend_paired bits base target (values branch)
  let actual := congrArg₂ (fun select table =>
    ExceptionalOffsetAveraging.prefixMultiplier count select table branch count)
      selection addition
  let reindex := prefix_multiplier_branch_map count (pairedWindowSelection windows)
    addend values branch count
  let full := ExceptionalOffsetAveraging.Chronology.signed_window_complete_powers
    (2 ^ 16) windows base target branch.1.val branch.2.val first second
  PLift.up (actual.trans (reindex.trans full))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
