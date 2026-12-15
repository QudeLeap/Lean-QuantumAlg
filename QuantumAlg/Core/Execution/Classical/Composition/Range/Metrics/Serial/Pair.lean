/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics

/-! # Add the two selected resource-path charges without expanding the caller's syntax -/

namespace QuantumAlg.Circuit.PathMetric

open Execution

variable {model : ExecutionModel} (metric : PathMetric model)
    {pre mid post : RuntimeCtx model.kind}

/-- Two compositional bounds consume the original typed serial path. -/
lemma serialPair_le (left : Circuit model pre mid true) (right : Circuit model mid post true)
    (leftBudget rightBudget : Nat)
    (before : ∀ path, metric.charge left path ≤ leftBudget)
    (after : ∀ path, metric.charge right path ≤ rightBudget) (path : (left.seq right).Path) :
    metric.charge (left.seq right) path ≤ leftBudget + rightBudget :=
  (metric.serial left right path).le.trans (Nat.add_le_add (before path.1) (after path.2))

end QuantumAlg.Circuit.PathMetric
