/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

import all QuantumAlg.Util.ExceptionalOffsetAveraging

/-!
# Total exceptional incidence for the measured two-exclusion domain

This exposes the finite SUM before the older existence argument. It does not
select a good offset and does not replace the actual program with a choice.
The predicate is Admissible, not the separate three-exclusion RNSLAdmissible.
-/

namespace QuantumAlg.ExceptionalOffsetAveraging

noncomputable section

open scoped BigOperators

variable {G Branch : Type*} [Group G]

local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

/-- The full offset/branch incidence sum is bounded without choosing any offset. -/
lemma sum_bad_card_branch_addends_le (offsets : Finset G) (branches : Finset Branch)
    (steps : Nat) (selected : Branch → Fin steps → Bool)
    (addend : Branch → Fin steps → G) :
    (∑ offset ∈ offsets, (branches.filter fun branch =>
      ¬ Admissible steps selected (addend branch) offset branch).card) ≤
        branches.card * (2 * steps) := by
  classical
  let bad : G → Branch → Prop := fun offset branch =>
    ¬ Admissible steps selected (addend branch) offset branch
  change (∑ offset ∈ offsets, (branches.filter (bad offset)).card) ≤ _
  calc
    (∑ offset ∈ offsets, (branches.filter (bad offset)).card) =
        ∑ branch ∈ branches, (offsets.filter fun offset => bad offset branch).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ _branch ∈ branches, 2 * steps := by
      apply Finset.sum_le_sum
      intro branch _
      exact badOffsets_card_le_two_mul offsets steps selected (addend branch) branch
    _ = branches.card * (2 * steps) := by simp

end

end QuantumAlg.ExceptionalOffsetAveraging
