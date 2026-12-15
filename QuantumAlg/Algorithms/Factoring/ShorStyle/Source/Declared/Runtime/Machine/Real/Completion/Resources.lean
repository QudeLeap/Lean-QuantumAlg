/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Completion
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Resources

/-! # The real paid Shor reset uses the capacity's original physical bank -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}

/-- Reset charges one binary measurement and at most one physical correction at each wire. -/
lemma reset_pool_le (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (path : (reset wires).Path) :
    (reset wires).resourcePool path ≤
      (3 * width) • ResourcePool.singleton (model := CapacityQuery.model width)
        (.measurement (2 : ℕ+)) +
      (3 * width) • ResourcePool.singleton (model := CapacityQuery.model width)
        (.gate .singleQubit) := by
  have wireCount := congrArg List.length (CapacityObservation.post_layout_wires ctx width wires)
  simp only [QuantumLayout.wires_length] at wireCount
  have instances : (CapacityObservation.post ctx width).systemCount = 3 * width := by
    omega
  have actual := ZReset.BankParallel.code_resourcePool_le
    (oracles := DeclaredSource.model width (2 * width)) (operations := BitWord.model)
    (services := .empty) (reset_qubits wires) path
  rw [instances] at actual
  exact actual

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound
