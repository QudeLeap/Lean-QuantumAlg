/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Initialized.Bank
import all QuantumAlg.Core.Execution.Preparation.Resources

/-! # The original real initializer's exact allocation and preparation events -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.Initialized

open Execution

noncomputable section

/-- One real latch clear and one dimension-two preparation per physical bank wire. -/
def readyEnvelope (N : Nat) : ResourcePool (executionModel N) :=
  ResourcePool.singleton (.classicalOperation
    (BitWord.selectedCoordinate (execution := executionModel N) (.bit .xor))) +
      (bankQubits N) • ResourcePool.singleton (model := executionModel N)
        (.preparation (2 : ℕ+))

/-- Actual storage allocation and physical preparation have precisely the independent ledger. -/
lemma ready_pool_eq (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (N : Nat) (path : (ready base noQuantum N).Path) :
    (ready base noQuantum N).resourcePool path = readyEnvelope N := by
  change ResourcePool.ofList
    ([.classicalOperation (.bit .xor)] ++ ZeroPreparation.eventTrace AlgorithmGate.model
      (DeclaredSource.model (modulusBits N) (phaseBits N)) (layout N) BitWord.model .empty) = _
  rw [ResourcePool.ofList_append]
  change ResourcePool.singleton (model := executionModel N)
    (.classicalOperation (.bit .xor)) +
    ZeroPreparation.eventCost AlgorithmGate.model
      (DeclaredSource.model (modulusBits N) (phaseBits N)) (layout N) BitWord.model .empty = _
  rw [ZeroPreparation.zeroPreparation_uniform_cost AlgorithmGate.model
    (DeclaredSource.model (modulusBits N) (phaseBits N)) (layout N) 2
      (fun _ => rfl) BitWord.model ClassicalOracleModel.empty]
  rfl

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.Initialized
