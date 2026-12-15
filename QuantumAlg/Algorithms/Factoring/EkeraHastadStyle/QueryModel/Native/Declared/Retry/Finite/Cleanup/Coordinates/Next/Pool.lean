/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Recovery
import all QuantumAlg.Core.Execution.Trace

/-! # Event-pool decomposition of the actual reused declared retry -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry

open Execution

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (input : Input N)

private lemma next_resourcePool_split (path : (next base noQuantum N input).Path) :
    (next base noQuantum N input).resourcePool path =
      (Batch.Recovery.next (callerContext base N)
        (caller_empty base noQuantum N) N input).resourcePool path.1 +
      (select base noQuantum N).resourcePool path.2 :=
  rfl

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry
