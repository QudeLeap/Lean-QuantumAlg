/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.Sparse.Reflection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Fast.Resources

/-! # Native counts for the P-256 instance of the common two-word reflection -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

noncomputable section

open Arithmetic.Point.Window.Reflection.Sparse

private abbrev fastP256Reflection := SparseInstance.reflectionProgram

private lemma reflection_ones :
    fastOnes SparseInstance.parameters SparseInstance.reflectionFits = 129 := by
  decide +kernel

private lemma reflection_time :
    fastTime SparseInstance.parameters SparseInstance.reflectionFits = 3828 := by
  rw [fastTime, reflection_ones]

/-- Same emitted gate ledger under the actual complete suffix placement. -/
private lemma fast_reflection_resources :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      fastP256Reflection.eventCost = 3314 ∧
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      fastP256Reflection.eventCost = 514 ∧
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      fastP256Reflection.eventCost = 0 ∧
    fastP256Reflection.evaluatedEventDepth Resource.Event.quantumDuration = 3828 := by
  have cnot := fastProgram_cnot_count SparseInstance.parameters SparseInstance.reflectionFits
  rw [reflection_ones] at cnot
  exact ⟨fastProgram_toffoli_count SparseInstance.parameters SparseInstance.reflectionFits,
    cnot, fastProgram_x_count SparseInstance.parameters SparseInstance.reflectionFits,
    (fastProgram_quantumTime _ _).trans reflection_time⟩

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
