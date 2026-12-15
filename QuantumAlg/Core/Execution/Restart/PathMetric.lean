/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics

/-! # Serial bounds with a path-dependent first iteration and fixed retry limits -/

namespace QuantumAlg.Circuit.PathMetric

open Execution

variable {model : ExecutionModel} {initial live final : RuntimeCtx model.kind}
  (metric : PathMetric model)

/-- Carry the charge on this very first path through all subsequent conditional retries.
The caller can bound that prefix from input validity without assuming all paths are supported. -/
lemma retry_le (first : Circuit model initial live) (pending : Circuit model live live)
    (terminal : Circuit model live final) (laterCount paidLimit terminalLimit : Nat)
    (pendingBound : ∀ path, metric.charge pending path ≤ paidLimit)
    (terminalBound : ∀ path, metric.charge terminal path ≤ terminalLimit)
    (path : ((first.seq (.forRange laterCount (fun _ => pending))).seq terminal).Path) :
    metric.charge ((first.seq (.forRange laterCount (fun _ => pending))).seq terminal) path ≤
      (metric.charge first path.1.1 + laterCount * paidLimit) + terminalLimit := by
  let later := Circuit.forRange laterCount (fun _ => pending)
  have charged := metric.forRange_le pending paidLimit pendingBound laterCount path.1.2
  exact (metric.serial (first.seq later) terminal path).le.trans (Nat.add_le_add
    ((metric.serial first later path.1).le.trans (Nat.add_le_add_left charged _))
    (terminalBound path.2))

end QuantumAlg.Circuit.PathMetric
