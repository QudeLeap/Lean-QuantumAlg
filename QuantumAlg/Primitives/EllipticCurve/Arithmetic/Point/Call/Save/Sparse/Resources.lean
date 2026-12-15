/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Save.Sparse
import all QuantumAlg.Components.Encoded.BitGates.QuantumTime

/-! # Exact resource addition of the original sparse Horner and complete false-N copy -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Save.Sparse

noncomputable section

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)

lemma program_eventCost : (program params within odd).eventCost =
    (horner params within odd).eventCost + (Inactive.program capacity).eventCost :=
  UnitaryCircuit.seq_eventCost _ _

lemma program_toffoli_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (program params within odd).eventCost =
        ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
          (horner params within odd).eventCost + capacity := by
  rw [program_eventCost, ResourcePool.count_add, Inactive.program_toffoli_count]

lemma program_cnot_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (program params within odd).eventCost =
        ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
          (horner params within odd).eventCost := by
  rw [program_eventCost, ResourcePool.count_add, Inactive.program_cnot_count, Nat.add_zero]

lemma program_x_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (program params within odd).eventCost =
        ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
          (horner params within odd).eventCost + 2 := by
  rw [program_eventCost, ResourcePool.count_add, Inactive.program_x_count]

lemma program_quantumTime :
    (program params within odd).evaluatedEventDepth Resource.Event.quantumDuration =
      (horner params within odd).evaluatedEventDepth Resource.Event.quantumDuration +
        (capacity + 2) := by
  rw [program, UnitaryCircuit.evaluatedEventDepth_seq, Inactive.program_quantumTime]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Save.Sparse
