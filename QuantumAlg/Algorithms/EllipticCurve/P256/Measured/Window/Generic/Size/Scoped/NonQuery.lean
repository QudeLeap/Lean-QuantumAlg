/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared.Physical
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Size.Scoped.Call.Literal
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Size.Scoped.ControlChildren
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Size.Scoped.Reflect
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.NonQuery
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Size.Scoped.Square

/-! # Literal size allowance for all actual non-lookup children -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution
open Arithmetic.Point Arithmetic.Point.Window Arithmetic.Point.Window.Query.Sparse.Source

noncomputable section

variable {ctx : RuntimeCtx .quantum} {high low : Nat} {bounded : high + low ≤ 15}
  (data : WindowProgramData SparseInstance.parameters 256 high low ctx bounded)
  (services : ClassicalOracleModel)

private lemma p256_scoped_non_query_static_le
    (query : Fin 6 → Circuit (Call.Control.model services) ctx ctx true) :
    (non_query_child_sizes (data.scopedChainChildrenWith query
      (data.physical.native SparseInstance.reflectionProgram))).total ≤ 591146238 :=
  non_query_static_le data services query SparseInstance.reflectionProgram
    (Call.p256_division_static_size_le data.physical (services := services))
    (Call.p256_multiplication_static_size_le data.physical (services := services))
    (Query.Sparse.SubtractSquare.p256_code_size_le data.physical (services := services))
    (Nat.le_refl (normalSize 256)) selected_reflection_word_size.le

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
