/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.ExceptionalOffsetAveraging

/-! # Admissible group offsets stay nonidentity along every chronological prefix -/

namespace QuantumAlg.ExceptionalOffsetAveraging

noncomputable section

variable {G Branch : Type*} [Group G]

/-- Every admissible prefix from a nonidentity offset avoids the group identity. -/
lemma admissible_prefix_nonidentity
    (count : Nat) (selected : Branch → Fin count → Bool) (addend : Fin count → G)
    (seed : G) (branch : Branch) (seedNonidentity : seed ≠ 1)
    (good : Admissible count selected addend seed branch) :
    ∀ processed : Nat, processed ≤ count →
      seed * prefixMultiplier count selected addend branch processed ≠
        1 := by
  intro processed
  induction processed with
  | zero =>
      intro _
      simpa only [prefixMultiplier, List.take_zero,
        List.foldl_nil, mul_one] using seedNonidentity
  | succ processed ih =>
      intro within
      have indexLt : processed < count := by omega
      rw [prefixMultiplier_succ count selected addend branch
        processed indexLt]
      by_cases active : selected branch ⟨processed, indexLt⟩ = true
      · rw [ite_eq_left active]
        intro same
        apply (good ⟨processed, indexLt⟩ active).2
        have appended :
            (seed * prefixMultiplier count selected addend branch
              processed) * addend ⟨processed, indexLt⟩ = 1 := by
          simpa only [mul_assoc] using same
        have cancelled := congrArg
          (fun point : G => point * (addend ⟨processed, indexLt⟩)⁻¹) appended
        simpa only [mul_assoc, mul_inv_cancel, mul_one, one_mul] using cancelled
      · rw [ite_eq_right active]
        exact ih (Nat.le_of_succ_le within)

end

end QuantumAlg.ExceptionalOffsetAveraging
