/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Bank
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Size.BankArithmetic

/-! # The size allowance for the two scoped tables and the inverse readout -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Arithmetic.Point.Window.Sampling
open ClassicalRoutines.EllipticCurve.WindowTables
open Arithmetic.Point.Window.Query.Sparse.Sequence
open Arithmetic.Point.Window.Query.Sparse.Sequence.BankScopeProgramData

noncomputable section

private lemma p256_table_width_literal_size (digit : Nat) (bounded : digit ≤ 16) :
    TableFrame.complete_table_static_budget digit ≤ 277241021 := by
  have powers : 2 ^ digit ≤ 65536 :=
    Nat.pow_le_pow_right (by decide) bounded
  have rows : 2 ^ digit - 1 ≤ 65535 := Nat.sub_le_sub_right powers 1
  have layer := Nat.add_le_add_left (Nat.mul_le_mul_left 241 rows) 1740
  have repeated := Nat.mul_le_mul bounded layer
  have tail := Nat.mul_le_mul_left 374 rows
  unfold TableFrame.complete_table_static_budget
  exact (Nat.add_le_add (Nat.add_le_add_left repeated 131) tail).trans (by decide)

private lemma scoped_bank_component_exact (high low chain : Nat) :
    scopedBankComponentBound 256 high low chain =
      5 + (1 + TableFrame.complete_table_static_budget (high + low + 1) +
        (256 + 2 ^ low + 2 + chain)) := by
  have tables : (scopedBankTableShapes 256 high low).length = 5 := rfl
  have feedback : (feedbackShapes 256 low).length = 256 + 2 ^ low + 2 :=
    shared_feedback_shapes_length 256 (2 ^ low)
  unfold scopedBankComponentBound
  rw [tables, feedback]

private lemma scoped_bank_components_with_overhead
    (high low nonQueryLimit : Nat) (active : Nat.succ (Nat.add high low) ≤ 16)
    (rows : 2 ^ low ≤ 256) :
    Nat.le
      (Nat.add 51352 (scopedBankComponentBound 256 high low (Nat.add 107156495607 nonQueryLimit)))
      (Nat.add 107433788500 nonQueryLimit) := by
  let chain := Nat.add 107156495607 nonQueryLimit
  let component := scopedBankComponentBound 256 high low chain
  let tableBudget := TableFrame.complete_table_static_budget (high + low + 1)
  have componentEq : component = feedbackTableStoredSize tableBudget (2 ^ low) nonQueryLimit :=
    scoped_bank_component_exact high low chain
  have tableFit : tableBudget ≤ 277241021 :=
    p256_table_width_literal_size (high + low + 1) active
  exact scoped_size_adds_table_and_feedback (Nat.add 51352 component) component
    tableBudget (2 ^ low) nonQueryLimit componentEq.le tableFit rows (Nat.le_refl _)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
