/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Uniform.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Coordinates

/-! # All stored paths obey the unmodified common quantum-coordinate allowances -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (width : Nat) (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) (count : Nat)

/-- The exact fixed decision stores both arms and each path obeys all three native gate counts. -/
lemma runAtCount_gate_le (path : (runAtCount base noQuantum width positive modulus count).code.Path)
    (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := CapacityQuery.model width) (.gate coordinate)
        ((runAtCount base noQuantum width positive modulus count).code.resourcePool path) ≤
      count * (match coordinate with
        | .toffoli => 0
        | .cnot => 4 * width ^ 2 + width
        | .singleQubit => 6 * width ^ 2 + 4 * width) := by
  have upper := runAtCount_pool_le base noQuantum width positive modulus count path
  exact ((ResourcePool.le_iff_count.mp upper) (.gate coordinate)).trans_eq
    (CapacityMachine.eventBudget_gates width count coordinate)

/-- Each actual attempt makes at most the original one declared query at its stored coordinate. -/
lemma runAtCount_queries_le
    (path : (runAtCount base noQuantum width positive modulus count).code.Path) :
    ResourcePool.count (model := CapacityQuery.model width)
      (.oracle DeclaredSource.Coordinate.modularExponentiation)
      ((runAtCount base noQuantum width positive modulus count).code.resourcePool path) ≤
      count := by
  have upper := runAtCount_pool_le base noQuantum width positive modulus count path
  exact ((ResourcePool.le_iff_count.mp upper) _).trans_eq
    (CapacityMachine.eventBudget_queries width count)

/-- Initialization prepares only the actual original binary bank. -/
lemma runAtCount_preparations_le
    (path : (runAtCount base noQuantum width positive modulus count).code.Path)
    (dimension : ℕ+) :
    ResourcePool.count (model := CapacityQuery.model width) (.preparation dimension)
      ((runAtCount base noQuantum width positive modulus count).code.resourcePool path) ≤
      if 2 = dimension then 3 * width else 0 := by
  have upper := runAtCount_pool_le base noQuantum width positive modulus count path
  exact ((ResourcePool.le_iff_count.mp upper) (.preparation dimension)).trans_eq
    (CapacityMachine.eventBudget_preparations width count dimension)

/-- Measurements retain the original binary phase and reset coordinates. -/
lemma runAtCount_measurements_le
    (path : (runAtCount base noQuantum width positive modulus count).code.Path)
    (dimension : ℕ+) :
    ResourcePool.count (model := CapacityQuery.model width) (.measurement dimension)
      ((runAtCount base noQuantum width positive modulus count).code.resourcePool path) ≤
      if 2 = dimension then count * (5 * width) else 0 := by
  have upper := runAtCount_pool_le base noQuantum width positive modulus count path
  exact ((ResourcePool.le_iff_count.mp upper) (.measurement dimension)).trans_eq
    (CapacityMachine.eventBudget_measurements width count dimension)

end

end QuantumAlg.Factoring.ShorStyle.Rational
