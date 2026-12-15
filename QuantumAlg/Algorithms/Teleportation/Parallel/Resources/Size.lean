/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Teleportation.Parallel.Construction
public import QuantumAlg.Algorithms.Teleportation.Parallel.Resources.Budget
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Algorithms.Teleportation.Parallel.Construction
import all QuantumAlg.Algorithms.Teleportation.Parallel.Size

/-! # Independent static allowance for the actual parallel teleportation run -/

namespace QuantumAlg.QuantumTeleportation.Parallel.Resources

/-- The actual run includes every stored Alice operation and both complete fixed feedback banks. -/
public lemma algorithm_run_size_le (count : Nat) :
    (Parallel.algorithm count).run.code.size ≤ staticBudget count :=
  (Parallel.code_size count).le

end QuantumAlg.QuantumTeleportation.Parallel.Resources
