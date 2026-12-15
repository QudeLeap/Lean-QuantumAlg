/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Recovery
import all QuantumAlg.Core.Execution.Trace

/-! # Event-pool decomposition of the actual first declared retry -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry

open Execution

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (input : Input N)

private lemma first_resourcePool_split (path : (first base noQuantum N input).Path) :
    (first base noQuantum N input).resourcePool path =
      0 + ((Batch.Recovery.first (callerContext base N)
        (caller_empty base noQuantum N) N input).resourcePool path.2.1 +
        (select base noQuantum N).resourcePool path.2.2) :=
  rfl

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry
