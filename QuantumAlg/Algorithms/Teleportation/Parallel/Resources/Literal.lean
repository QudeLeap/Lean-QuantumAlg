/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Resources.Budget

/-!
# Exact literal resource limits for parallel teleportation

The independent event and storage expressions keep the original limits at
all bank sizes, including zero. Repeated native coordinates are collected
additively; no execution value is used to define a limit.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Resources

noncomputable section

/-- The original event ledger has the explicit three-coordinate form. -/
lemma eventBudget_literal (count : Nat) :
    eventBudget count =
      ResourcePool.ofCounts (model := Parallel.model)
        [(.gate .cnot, count), (.gate .singleQubit, 3 * count),
          (.measurement (2 : ℕ+), 2 * count)] := by
  apply Multiset.ext.mpr
  intro event
  change ResourcePool.count event (eventBudget count) =
    ResourcePool.count event
      (ResourcePool.ofCounts (model := Parallel.model)
        [(.gate .cnot, count), (.gate .singleQubit, 3 * count),
          (.measurement (2 : ℕ+), 2 * count)])
  simp only [eventBudget, aliceBudget, ResourcePool.ofCounts, ResourcePool.count_add,
    ResourcePool.count_nsmul, ResourcePool.count_singleton, ResourcePool.count_zero]
  split_ifs <;> omega

/-- All supplied quantum systems and retained result cells remain in the resident limit. -/
lemma residentBudget_literal (count : Nat) :
    residentBudget count =
      SpacePool.ofCounts [(.quantumSystems 2, 3 * count), (.classicalBits, 2 * count)] := by
  funext axis
  cases axis with
  | classicalBits => simp [residentBudget, SpacePool.ofCounts]
  | quantumSystems dimension => simp [residentBudget, SpacePool.ofCounts, eq_comm]

/-- The auxiliary limit counts exactly the real retained result cells. -/
lemma auxiliaryBudget_literal (count : Nat) :
    auxiliaryBudget count = SpacePool.ofCounts [(.classicalBits, 2 * count)] := by
  funext axis
  cases axis with
  | classicalBits => simp [auxiliaryBudget, SpacePool.ofCounts]
  | quantumSystems dimension => simp [auxiliaryBudget, SpacePool.ofCounts]

end

end QuantumAlg.QuantumTeleportation.Parallel.Resources
