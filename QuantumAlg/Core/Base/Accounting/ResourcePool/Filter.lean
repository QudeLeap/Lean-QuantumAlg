/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Accounting.ResourcePool

/-! # Filtering finite arrays of native counts without expanding their multiplicities -/

namespace QuantumAlg.ResourcePool

variable {model : ExecutionModel} (keep : Resource.Event model → Prop) [DecidablePred keep]

/-- A retained coordinate keeps its full multiplicity; an excluded coordinate contributes zero. -/
lemma filter_literalSingleton (event : Resource.Event model) (amount : Nat) :
    (singleton event amount).filter keep = if keep event then singleton event amount else 0 := by
  induction amount with
  | zero => simp
  | succ amount ih =>
    by_cases retained : keep event
    · simp only [ite_eq_left retained] at ih ⊢
      change (Multiset.replicate (amount + 1) event).filter keep =
        Multiset.replicate (amount + 1) event
      rw [Multiset.replicate_succ, Multiset.filter_cons_of_pos (p := keep) _ retained]
      exact congrArg (fun pool : ResourcePool model => event ::ₘ pool) ih
    · simp only [ite_eq_right retained] at ih ⊢
      change (Multiset.replicate (amount + 1) event).filter keep = 0
      rw [Multiset.replicate_succ, Multiset.filter_cons_of_neg (p := keep) _ retained]
      exact ih

/-- The finite projection distributes across arbitrary compact pool repetition. -/
lemma filter_literalScale (amount : Nat) (pool : ResourcePool model) :
    (scale amount pool).filter keep = scale amount (pool.filter keep) := by
  induction amount with
  | zero => simp
  | succ amount ih =>
    simp only [scale_succ, Multiset.filter_add, ih]

/-- The finite projection commutes with the alternate-branch maximum at each native coordinate. -/
lemma filter_literalMax (first second : ResourcePool model) :
    (max first second).filter keep = max (first.filter keep) (second.filter keep) :=
  Multiset.filter_union keep first second

/-- Filtering a literal occurrence list retains exactly the listed native events. -/
lemma filter_literalList (events : List (Resource.Event model)) :
    (ofList events).filter keep = ofList (events.filter fun event => decide (keep event)) :=
  Multiset.filter_coe keep events

/-- Filtering a literal count list never materializes the repeated events. -/
lemma filter_literalCounts (entries : List (Resource.Event model × Nat)) :
    (ofCounts entries).filter keep =
      ofCounts (entries.filter fun entry => decide (keep entry.1)) := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    by_cases retained : keep entry.1
    · simp [ofCounts_cons, filter_literalSingleton, retained, ih]
    · simp [ofCounts_cons, filter_literalSingleton, retained, ih]

/-- A fixed finite list of independent allowances can be projected before summing. -/
lemma filter_literalSum (pools : List (ResourcePool model)) :
    pools.sum.filter keep = (pools.map (fun pool => pool.filter keep)).sum := by
  induction pools with
  | nil => rfl
  | cons pool pools ih =>
    simp only [List.sum_cons, Multiset.filter_add, List.map_cons, ih]

end QuantumAlg.ResourcePool
