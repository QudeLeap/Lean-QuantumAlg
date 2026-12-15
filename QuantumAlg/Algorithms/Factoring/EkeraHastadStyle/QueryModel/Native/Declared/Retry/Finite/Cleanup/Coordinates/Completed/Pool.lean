/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry
import all QuantumAlg.Core.Execution.Trace

/-! # Event-pool decomposition of the actual completed reused declared retry -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
namespace Cleanup

open Execution

private lemma resourcePool_three_seq {allowAllocation : Bool} {execution : ExecutionModel}
    {start prepared packed finish : RuntimeCtx execution.kind}
    (first : Circuit execution start prepared allowAllocation)
    (second : Circuit execution prepared packed allowAllocation)
    (third : Circuit execution packed finish allowAllocation)
    (path : ((first.seq second).seq third).Path) :
    ((first.seq second).seq third).resourcePool path =
      (first.resourcePool path.1.1 + second.resourcePool path.1.2) +
        third.resourcePool path.2 :=
  rfl

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (input : Input N)

private lemma next_completed_resourcePool_split
    (path : (nextCompletedCode base noQuantum N input).Path) :
    (nextCompletedCode base noQuantum N input).resourcePool path =
      ((Retry.next base noQuantum N input).resourcePool path.1.1 +
        (Retry.pack base noQuantum N).resourcePool path.1.2) +
      (reset base noQuantum N).resourcePool path.2 :=
  resourcePool_three_seq (Retry.next base noQuantum N input) (Retry.pack base noQuantum N)
    (reset base noQuantum N) path

end Cleanup
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
