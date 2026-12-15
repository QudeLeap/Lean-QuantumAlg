/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Resources.Space
import all QuantumAlg.Algorithms.SuperdenseCoding.ContextResources
import all QuantumAlg.Algorithms.SuperdenseCoding.Resources
import all QuantumAlg.Core.Base.Accounting.Space

/-! # The literal superdense-coding space counts agree with the actual execution ledger -/

namespace QuantumAlg.SuperdenseCoding

noncomputable section

open _root_.QuantumAlg.SuperdenseCoding.Execution

private lemma literal_resident_matches (count : Nat) :
    SpacePool.ofCounts (kind := .quantum) [(.classicalBits, 4 * count),
      (.quantumSystems 2, 2 * count)] = residentBudget count := by
  ext axis
  cases axis with
  | classicalBits =>
    simp [residentBudget, residentPeakBudget, baseResidentBudget, SpacePool.ofCounts]
  | quantumSystems dimension =>
    simp [residentBudget, residentPeakBudget, baseResidentBudget, SpacePool.ofCounts, eq_comm]

private lemma literal_auxiliary_matches (count : Nat) :
    SpacePool.ofCounts (kind := .quantum) [(.classicalBits, 2 * count)] =
      auxiliaryBudget count := by
  ext axis
  cases axis <;> simp [auxiliaryBudget, auxiliaryPeakBudget, baseAuxiliaryBudget,
    SpacePool.ofCounts]

end
end QuantumAlg.SuperdenseCoding
