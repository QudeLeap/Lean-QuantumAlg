/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Components.Classical.Model.BitWord
import all QuantumAlg.Components.GateModel.Algorithm

/-! # Exact translations of the private pool join into literal coordinates -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

noncomputable section

/-- Shared budget model for native recovery, irrespective of declared quantum queries. -/
abbrev recoveryLiteralModel (oracles : OracleModel) : ExecutionModel :=
  .quantum AlgorithmGate.model oracles BitWord.model .empty

/-- Distinct native labels remain distinct after embedding them in the recovery model. -/
lemma count_classical_singleton_of_ne (oracles : OracleModel)
    {left right : Resource.ClassicalOpLabel} (different : left ≠ right) :
    ResourcePool.count (.classicalOperation left : Resource.Event (recoveryLiteralModel oracles))
      (ResourcePool.singleton (.classicalOperation right)) = 0 :=
  ResourcePool.count_singleton_of_ne
    (fun same => different (Resource.Event.classicalOperation.inj same)) 1

variable {model : ExecutionModel}

lemma poolMax_add_left (common left right : ResourcePool model) :
    ResourcePool.max (common + left) (common + right) = common + ResourcePool.max left right := by
  apply Multiset.ext.mpr
  intro event
  change ResourcePool.count event _ = ResourcePool.count event _
  simp only [ResourcePool.count_max, ResourcePool.count_add, Nat.add_max_add_left]

lemma poolMax_add_right (left right common : ResourcePool model) :
    ResourcePool.max (left + common) (right + common) = ResourcePool.max left right + common := by
  apply Multiset.ext.mpr
  intro event
  change ResourcePool.count event _ = ResourcePool.count event _
  simp only [ResourcePool.count_max, ResourcePool.count_add, Nat.add_max_add_right]

lemma poolMax_eq_add_of_disjoint (left right : ResourcePool model)
    (separate : ∀ event, ResourcePool.count event left = 0 ∨ ResourcePool.count event right = 0) :
    ResourcePool.max left right = left + right := by
  apply Multiset.ext.mpr
  intro event
  change ResourcePool.count event _ = ResourcePool.count event _
  simp only [ResourcePool.count_max, ResourcePool.count_add]
  rcases separate event with noneLeft | noneRight
  · simp only [noneLeft, Nat.zero_add, Nat.zero_max]
  · simp only [noneRight, Nat.add_zero, Nat.max_zero]

lemma poolMax_zero (pool : ResourcePool model) : ResourcePool.max pool 0 = pool := by
  apply Multiset.ext.mpr
  intro event
  change ResourcePool.count event _ = ResourcePool.count event _
  simp only [ResourcePool.count_max, ResourcePool.count_zero, Nat.max_zero]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
