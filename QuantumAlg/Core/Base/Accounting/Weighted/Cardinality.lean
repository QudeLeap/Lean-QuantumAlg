/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Core.Base.Accounting.Weighted
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-! # Total and classical counts in a native event ledger -/

namespace QuantumAlg.ResourcePool

variable {model : ExecutionModel}

/-- A unit charge counts every event, including repetitions. -/
lemma weightedCount_unit (pool : ResourcePool model) :
    weightedCount (fun _ => 1) pool = pool.card := by
  simp [weightedCount, Multiset.map_const']

/-- Removing all but the native classical instructions cannot increase the event count. -/
lemma classical_weight_le_card (pool : ResourcePool model) :
    weightedCount Resource.Event.classicalOperationWeight pool ≤ pool.card := by
  rw [← weightedCount_unit]
  exact Multiset.sum_map_le_sum_map Resource.Event.classicalOperationWeight
    (fun _ : Resource.Event model => 1) (s := pool)
    (fun event _ => by cases event <;> simp [Resource.Event.classicalOperationWeight])

end QuantumAlg.ResourcePool
