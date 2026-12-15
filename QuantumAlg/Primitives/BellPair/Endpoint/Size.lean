/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.BellPair.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.BellPair.Endpoint.Execution
import all QuantumAlg.Primitives.BellPair.Construction
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Base.Accounting.Space

/-! # Stored size of the complete Bell pair preparation execution -/

namespace QuantumAlg.BellStatePreparation

/-- Count the actual source word, its physical placement and the execution wrapper. -/
public lemma algorithm_codeSize :
    algorithm.run.code.size = 5 := by
  change code.size = 5
  rfl

/-- The supplied qubit allowance contains exactly the original dimension-two coordinate. -/
public lemma literalSpaceBudget : SpacePool.ofCounts [(.quantumSystems 2, 2)] = spaceBudget := by
  funext axis
  cases axis <;> simp [SpacePool.ofCounts, spaceBudget]

end QuantumAlg.BellStatePreparation
