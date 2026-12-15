/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.Sparse.Resources.Kernel
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Square

/-! # The P-256 size bound for the placed negative-square child -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace Query.Sparse.SubtractSquare

noncomputable section

open Execution Arithmetic.P256.SparseInstance
open Arithmetic.Sparse

private lemma square_forward_literal (odd : modulus parameters % 2 = 1) :
    squareForwardSize parameters odd = 37792002 := by
  have nodes := KernelNumbers.horner_size_formula odd fun w selected double =>
    1 + (1 + w + (selected + (w - 1) * (1 + (1 + double) + selected))) + (1 + (1 + double))
  exact nodes

variable {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : Call.Sparse.Parameters parameters capacity ctx)

/-- The actual P-256 child stores both copies, the inverse MAC and all three placements. -/
lemma p256_code_size_le : (code (services := services) physical).size ≤ 75585035 := by
  have bound := square_code_size_le (services := services) physical
  have size := congrArg (fun n : Nat => 4 * 256 + 2 * n + 7)
    (square_forward_literal physical.odd)
  exact bound.trans_eq size

end

end Query.Sparse.SubtractSquare

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
