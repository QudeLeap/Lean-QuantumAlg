/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Congruence of complete finite retained-record fibers

Pointwise equal contributions give equal full sums in any additive commutative
monoid, under the same record and its actual equality decision. This pure
finite-sum result has no quantum, backend, support or numerical-domain premise.
-/

namespace QuantumAlg.FiniteSum

open scoped BigOperators

/-- Full pointwise equalities transport through the unchanged finite retained record fiber. -/
public lemma retained_fiber_pointwise_congr
    {Original Outcome Label Value : Type} [Fintype Original] [Fintype Outcome]
    [AddCommMonoid Value]
    (record : Original → Outcome → Label) (selected : Label)
    (decision : ∀ original outcome, Decidable (record original outcome = selected))
    (left right : Original → Outcome → Value)
    (same : ∀ original outcome, left original outcome = right original outcome) :
    (∑ original, ∑ outcome,
      @ite Value (record original outcome = selected) (decision original outcome)
        (left original outcome) 0) =
      ∑ original, ∑ outcome,
        @ite Value (record original outcome = selected) (decision original outcome)
          (right original outcome) 0 := by
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  exact congrArg (fun value => @ite Value (record original outcome = selected)
    (decision original outcome) value 0) (same original outcome)

end QuantumAlg.FiniteSum
