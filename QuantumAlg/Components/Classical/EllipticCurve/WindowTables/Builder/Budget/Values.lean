/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Budget

/-!
# Exact cost of constructing a five-array table

The first layer is a seed. Each later layer doubles the number of rows.
Summing these layers and the final conversion gives a formula in the field
and digit widths. Window-base preparation and the two chronological streams
are charged separately.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.TableFrame

/-- The zero-bit table contains only its five explicitly cleared identity entries. -/
lemma constructionBudget_zero (fieldWidth : Nat) : constructionBudget fieldWidth 0 = 5 := by
  simp [constructionBudget, BatchFrame.eventBudget]

private lemma nonemptyRows (k : Nat) : 2 ^ (k + 1) - 1 ≠ 0 := by
  rw [pow_succ]
  have := Nat.two_pow_pos k
  omega

private lemma layerBudget_next (w k : Nat) :
    layerBudget w (k + 1) = 60 * w + 139 + 59 * 2 ^ (k + 1) := by
  simp only [layerBudget, seedBudget, BatchFrame.eventBudget, ite_eq_right (nonemptyRows k),
    ite_eq_right (Nat.succ_ne_zero k)]
  have := Nat.two_pow_pos (k + 1)
  omega

private lemma layers (w k : Nat) :
    (∑ level : Fin (k + 1), layerBudget w level.val) =
      2 + k * (60 * w + 139) + 118 * (2 ^ k - 1) := by
  induction k with
  | zero => simp [layerBudget, seedBudget, BatchFrame.eventBudget]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, layerBudget_next]
    rw [Nat.succ_mul k (60 * w + 139), pow_succ]
    have := Nat.two_pow_pos k
    omega

/-- Exact sum for every nonempty bank, including an enable-only terminal digit. -/
lemma constructionBudget_next (w k : Nat) :
    constructionBudget w (k + 1) =
      154 + 30 * w + k * (60 * w + 139) + 270 * (2 ^ k - 1) := by
  simp only [constructionBudget, layers, BatchFrame.eventBudget, ite_eq_right (nonemptyRows k)]
  rw [pow_succ]
  have := Nat.two_pow_pos k
  omega

/-- One full sixteen-bit five-array build over 256-bit field words. -/
lemma constructionBudget_full16 : constructionBudget 256 16 = 9087409 :=
  (constructionBudget_next 256 15).trans (by decide)

/-- One four-bit tail five-array build over the same 256-bit field words. -/
lemma constructionBudget_tail4 : constructionBudget 256 4 = 56221 :=
  (constructionBudget_next 256 3).trans (by decide)

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.TableFrame
