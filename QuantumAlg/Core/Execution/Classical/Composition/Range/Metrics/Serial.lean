/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics

/-! # Add the original selected paths in nested serial composition -/

namespace QuantumAlg.Circuit.PathMetric

open Execution

variable {model : ExecutionModel} (metric : PathMetric model)
  {start first second finish : RuntimeCtx model.kind}

/-- Three original stages add their independent limits on the same nested selected path. -/
lemma serialThree_le
    (a : Circuit model start first true) (b : Circuit model first second true)
    (c : Circuit model second finish true) (aLimit bLimit cLimit : Nat)
    (firstBound : ∀ path, metric.charge a path ≤ aLimit)
    (middleBound : ∀ path, metric.charge b path ≤ bLimit)
    (lastBound : ∀ path, metric.charge c path ≤ cLimit)
    (path : ((a.seq b).seq c).Path) :
    metric.charge ((a.seq b).seq c) path ≤ aLimit + bLimit + cLimit :=
  (metric.serial (a.seq b) c path).le.trans (Nat.add_le_add
    ((metric.serial a b path.1).le.trans
      (Nat.add_le_add (firstBound path.1.1) (middleBound path.1.2))) (lastBound path.2))

end QuantumAlg.Circuit.PathMetric
