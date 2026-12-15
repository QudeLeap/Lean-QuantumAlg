/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.Sparse.Resources.Kernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.SharedEEA.Size

/-! # P-256 certificates for the two generated measured arithmetic calls -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call

open Execution Arithmetic.P256.SparseInstance MAU.Inversion.SharedEEA.Scanned

noncomputable section

private lemma p256_product_size (odd : Arithmetic.Sparse.modulus parameters % 2 = 1) :
    Sparse.Parameters.productSize parameters odd = 37749835 := by
  have nodes := KernelNumbers.horner_size_formula odd fun w selected double =>
    1 + w + (selected + (w - 1) * (1 + double + selected))
  exact nodes

variable {ctx : RuntimeCtx .quantum} (physical : Sparse.Parameters parameters 256 ctx)
  {services : ClassicalOracleModel}

private lemma p256_arithmetic_size_le (kind : Kind) :
    (physical.code (services := services) kind).size ≤ arithmeticSize 256 35586669 37749835 kind :=
  arithmetic_size_of_bounds physical kind (ControlledParallel.p256_program_size_le _)
    (p256_product_size physical.odd).le

private lemma p256_division_static_size_le :
    (physical.code (services := services) .division).size ≤ 257770797 :=
  p256_arithmetic_size_le physical .division

private lemma p256_multiplication_static_size_le :
    (physical.code (services := services) .multiplication).size ≤ 257770790 :=
  p256_arithmetic_size_le physical .multiplication

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
