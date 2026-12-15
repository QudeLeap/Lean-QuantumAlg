/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry
import all QuantumAlg.Core.Execution.Time

/-! # The exact native time of each physically completed reused retry -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
namespace Cleanup

open Execution

private lemma quantumTime_three_seq {allowAllocation : Bool} {execution : ExecutionModel}
    {start sampled packed finish : RuntimeCtx execution.kind}
    (first : Circuit execution start sampled allowAllocation)
    (second : Circuit execution sampled packed allowAllocation)
    (third : Circuit execution packed finish allowAllocation)
    (path : ((first.seq second).seq third).Path) :
    ((first.seq second).seq third).quantumTime path =
      first.quantumTime path.1.1 + second.quantumTime path.1.2 + third.quantumTime path.2 :=
  rfl

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (input : Input N)

private lemma nextCompleted_quantumTime_parts
    (path : (nextCompletedCode base noQuantum N input).Path) :
    (nextCompletedCode base noQuantum N input).quantumTime path =
      (Retry.next base noQuantum N input).quantumTime path.1.1 + 0 +
        (reset base noQuantum N).quantumTime path.2 :=
  quantumTime_three_seq (Retry.next base noQuantum N input) (Retry.pack base noQuantum N)
    (reset base noQuantum N) path

end Cleanup
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
