/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement

/-! # Exact native cost of the real placed gap Hadamards -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {degree : Nat} {oracles : OracleModel}
    (position : Fin degree ↪ Fin ctx.systemCount)
    (qubit : ∀ index, (ctx.quantumLayout.wire (position index)).dimension = 2)
    (lower upper : Fin degree) (ordered : lower < upper)

local notation "word" => gapHadamards (oracles := oracles) position qubit lower upper ordered

/-- Every actual placed open-controlled H contributes four one-qubit gates. -/
lemma gapHadamards_single_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model oracles) (.gate .singleQubit)
      (word).eventCost = 4 * (upper.val - lower.val) := by
  rw [gapHadamards, UnitaryCircuit.indexedProduct_eventCost, ResourcePool.count_add,
    ResourcePool.count_finset_sum]
  simp_rw [openHadamard, UnitaryCircuit.placeAt_eventCost,
    Gate.OpenControl.hadamard_eventCost, ResourcePool.count_add]
  simp [Nat.mul_comm]

/-- Every actual placed open-controlled H contributes one CNOT. -/
lemma gapHadamards_cnot_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model oracles) (.gate .cnot)
      (word).eventCost = upper.val - lower.val := by
  rw [gapHadamards, UnitaryCircuit.indexedProduct_eventCost, ResourcePool.count_add,
    ResourcePool.count_finset_sum]
  simp_rw [openHadamard, UnitaryCircuit.placeAt_eventCost,
    Gate.OpenControl.hadamard_eventCost, ResourcePool.count_add]
  simp

/-- The original local parallel pairs and intervening CNOT give three layers per offset. -/
lemma gapHadamards_unit_depth :
    (word).evaluatedEventDepth (fun _ => 1) = 3 * (upper.val - lower.val) := by
  rw [gapHadamards, UnitaryCircuit.evaluatedEventDepth_indexedProduct]
  simp_rw [openHadamard, UnitaryCircuit.placeAt_evaluatedEventDepth,
    Gate.OpenControl.hadamard_unit_depth]
  simp [Nat.mul_comm]

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
