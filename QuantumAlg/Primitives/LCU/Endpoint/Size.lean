/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.LCU.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.LCU.Endpoint.Execution
import all QuantumAlg.Primitives.LCU.Construction
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.Circuit.Size

/-! # Stored size of the complete linear combination of unitaries execution -/

namespace QuantumAlg.LinearCombinationOfUnitaries

/-- Count the actual source word, its physical placement and the execution wrapper. -/
public lemma algorithm_codeSize (a n : Nat) :
    (algorithm a n).run.code.size = 9 := by
  change (code a n).size = 9
  rfl

end QuantumAlg.LinearCombinationOfUnitaries
