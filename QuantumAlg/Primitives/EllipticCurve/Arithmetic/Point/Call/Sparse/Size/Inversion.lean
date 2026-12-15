/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Size

/-! # Stored sizes of the actual fixed inversion children -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse

namespace Parameters

open Execution EncodedBit MAU.Inversion.SharedEEA.Scanned

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Sparse.Parameters params capacity ctx) {services : ClassicalOracleModel}

/-- The genuine normal EEA includes the actual carrier and Window placements. -/
lemma normal_child_size :
    (physical.native (services := services) physical.normalProgram).size =
      8 + (ControlledParallel.program (Arithmetic.Sparse.modulus params)
        physical.nontrivial).size := by
  rw [native_size, normalProgram, window_size, Inversion.normal_size]
  omega

/-- The genuine reused forward stores the extra work-role placement. -/
lemma forward_child_size :
    (physical.native (services := services) physical.forwardProgram).size =
      9 + (ControlledParallel.program (Arithmetic.Sparse.modulus params)
        physical.nontrivial).size := by
  rw [native_size, forwardProgram, window_size, Inversion.forward_size]
  omega

/-- The genuine reused backward retains its fresh reversal and all three outer wrappers. -/
lemma backward_child_size_le :
    (physical.native (services := services) physical.backwardProgram).size ≤
      12 + 2 * (ControlledParallel.program (Arithmetic.Sparse.modulus params)
        physical.nontrivial).size := by
  rw [native_size, backwardProgram, window_size]
  have actual := Inversion.backward_size_le (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin physical.nontrivial
  omega

end

end Parameters

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
