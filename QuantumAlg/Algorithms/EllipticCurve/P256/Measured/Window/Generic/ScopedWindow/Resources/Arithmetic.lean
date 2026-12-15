/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Kernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.Sparse.Resources.Kernel

/-! # The two elementary P-256 gate counts used by the shared window proofs -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit Arithmetic.Point.Window SparseInstance.KernelNumbers

noncomputable section

private def addition : Cost.Charge
  | .toffoli => 52346
  | .cnot => 508
  | .singleQubit => 0

private lemma addition_cost : Cost.AdditionCost SparseInstance.parameters addition := by
  intro coordinate
  cases coordinate with
  | toffoli => exact SparseInstance.KernelNumbers.addition_toffoli
  | cnot => exact SparseInstance.KernelNumbers.addition_cnot
  | singleQubit => exact SparseInstance.KernelNumbers.addition_single

private def fixedKernel : Cost.Kernel where
  add := addition
  double
    | .toffoli => 18267
    | .cnot => 2179
    | .singleQubit => 508

private lemma kernel_valid : Cost.Valid SparseInstance.parameters fixedKernel := by
  refine ⟨addition_cost, ?_⟩
  intro odd coordinate
  cases coordinate with
  | toffoli => exact doubling_toffoli odd
  | cnot => exact doubling_cnot odd
  | singleQubit => exact doubling_single odd

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
