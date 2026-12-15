/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Branch

/-! # Preservation of each selected weight preserves all positive recorded reads -/

namespace QuantumAlg.ExecutionState

noncomputable section

variable {Before After Value : Type} [Fintype Before] [Fintype After] {R : Register}

/-- Every positive record in the actual output has the original supported read. -/
lemma read_eq_of_selectClassical_mass_eq
    (decision : DecidableEq Value) (input : ExecutionState Before R)
    (output : ExecutionState After R) (readBefore : Before → Value) (readAfter : After → Value)
    (observed : Value)
    (supported : ∀ entry, 0 < (input.block entry).mass → readBefore entry = observed)
    (preserves : ∀ value,
      (@selectClassical After Value _ R decision output readAfter value).mass =
        (@selectClassical Before Value _ R decision input readBefore value).mass)
    (returned : After) (positive : 0 < (output.block returned).mass) :
    readAfter returned = observed := by
  let _ : DecidableEq Value := decision
  by_contra different
  have inputZero : (input.selectClassical readBefore (readAfter returned)).mass = 0 := by
    rw [selectClassical_mass]
    apply Finset.sum_eq_zero
    intro entry _
    by_cases read : readBefore entry = readAfter returned
    · rw [ite_eq_left read]
      apply le_antisymm _ (input.block entry).mass_nonneg
      exact le_of_not_gt (fun nonzero => different (read.symm.trans (supported entry nonzero)))
    · exact ite_eq_right read
  have zero : (output.selectClassical readAfter (readAfter returned)).mass = 0 :=
    (preserves (readAfter returned)).trans inputZero
  rw [selectClassical_mass] at zero
  have selected := Finset.single_le_sum
    (s := (Finset.univ : Finset After))
    (f := fun entry =>
      if readAfter entry = readAfter returned then (output.block entry).mass else 0)
    (fun entry _ => by
      split_ifs
      · exact (output.block entry).mass_nonneg
      · exact le_rfl) (Finset.mem_univ returned)
  rw [ite_eq_left rfl, zero] at selected
  exact (not_le_of_gt positive) selected

end

end QuantumAlg.ExecutionState
