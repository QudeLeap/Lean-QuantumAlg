/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.GHZ.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.GHZ.Endpoint.Execution
import all QuantumAlg.Primitives.GHZ.Construction
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Base.Accounting.Space

/-! # Stored size of the complete GHZ preparation execution -/

namespace QuantumAlg.GHZStatePreparation

/-- Count the actual source word, its physical placement and the execution wrapper. -/
public lemma algorithm_codeSize :
    algorithm.run.code.size = 9 := by
  change code.size = 9
  rfl

/-- The supplied qubit allowance contains exactly the original dimension-two coordinate. -/
public lemma literalSpaceBudget : SpacePool.ofCounts [(.quantumSystems 2, 3)] = spaceBudget := by
  funext axis
  cases axis <;> simp [SpacePool.ofCounts, spaceBudget]

end QuantumAlg.GHZStatePreparation
