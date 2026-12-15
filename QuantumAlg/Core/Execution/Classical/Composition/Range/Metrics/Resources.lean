/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight

/-! # Gate, quantum-time and classical-operation metrics of actual execution paths -/

namespace QuantumAlg.Circuit.PathMetric

open Execution

variable {model : ExecutionModel}

/-- One particular native event counts its exact occurrences in the path multiset. -/
noncomputable def eventCount (focus : Resource.Event model) : PathMetric model where
  charge := fun code path => ResourcePool.count focus (code.resourcePool path)
  empty := fun _ => ResourcePool.count_zero focus
  serial := fun first second path => Circuit.resourcePool_count_seq first second focus path
  workspace := fun _ _ _ _ _ _ => rfl

/-- Native dependency time uses the very same physical path and its serial expression. -/
noncomputable def nativeTime : PathMetric model where
  charge := fun code path => code.quantumTime path
  empty := fun _ => rfl
  serial := fun first second path => Circuit.quantumTime_seq first second path.1 path.2
  workspace := fun _ _ _ _ _ _ => rfl

/-- All native classical operations, including the physical mask copies, have weight one. -/
noncomputable def classicalWork : PathMetric model where
  charge := fun code path => ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    (code.resourcePool path)
  empty := fun _ => ResourcePool.weightedCount_zero Resource.Event.classicalOperationWeight
  serial := fun left right path => by
    let weight := Resource.Event.classicalOperationWeight (model := model)
    change ResourcePool.weightedCount weight
      (ResourcePool.ofList (left.eventTrace path.1 ++ right.eventTrace path.2)) =
        ResourcePool.weightedCount weight (ResourcePool.ofList (left.eventTrace path.1)) +
          ResourcePool.weightedCount weight (ResourcePool.ofList (right.eventTrace path.2))
    rw [ResourcePool.ofList_append, ResourcePool.weightedCount_add]
  workspace := fun _ _ _ _ _ _ => rfl

end QuantumAlg.Circuit.PathMetric
