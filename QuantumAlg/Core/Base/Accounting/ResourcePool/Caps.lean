/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Accounting.ResourcePool

/-! # Tightening independent allowances at two identical native coordinates -/

namespace QuantumAlg.ResourcePool

attribute [local instance] Classical.propDecidable
attribute [local irreducible] ResourcePool.count

/-- Replace two valid coordinate ceilings, retaining every other native event allowance. -/
lemma replaceTwo_le {model : ExecutionModel} (pool envelope : ResourcePool model)
    (first second : Resource.Event model) (firstCap secondCap : Nat)
    (under : pool ≤ envelope)
    (firstBound : count first pool ≤ firstCap) (secondBound : count second pool ≤ secondCap) :
    pool ≤ singleton first firstCap + (singleton second secondCap +
      envelope.filter (fun event => event ≠ first ∧ event ≠ second)) := by
  apply le_iff_count.mpr
  intro focus
  rw [count_add, count_add]
  by_cases focusFirst : focus = first
  · subst focus
    rw [count_singleton_self]
    exact Nat.le_trans firstBound (Nat.le_add_right ..)
  by_cases focusSecond : focus = second
  · subst focus
    rw [count_singleton_self]
    apply Nat.le_trans secondBound
    exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)
  have complete := le_iff_count.mp under focus
  have filtered : count focus (envelope.filter (fun event => event ≠ first ∧ event ≠ second)) =
      count focus envelope := by
    unfold count
    exact Multiset.count_filter_of_pos
      (p := fun event => event ≠ first ∧ event ≠ second)
      (s := envelope) (a := focus) ⟨focusFirst, focusSecond⟩
  rw [count_singleton_of_ne focusFirst, count_singleton_of_ne focusSecond, filtered]
  simpa only [Nat.zero_add] using complete

end QuantumAlg.ResourcePool
