/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Recovery
import all QuantumAlg.Core.Execution.Time

/-! # The exact native time splits of actual first and reused retries -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry

open Execution

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (input : Input N)

private lemma first_quantumTime_parts (path : (first base noQuantum N input).Path) :
    (first base noQuantum N input).quantumTime path =
      0 + ((Batch.Recovery.first (callerContext base N)
        (caller_empty base noQuantum N) N input).quantumTime path.2.1 +
        (select base noQuantum N).quantumTime path.2.2) :=
  rfl

private lemma next_quantumTime_parts (path : (next base noQuantum N input).Path) :
    (next base noQuantum N input).quantumTime path =
      (Batch.Recovery.next (callerContext base N)
        (caller_empty base noQuantum N) N input).quantumTime path.1 +
        (select base noQuantum N).quantumTime path.2 :=
  rfl

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry
