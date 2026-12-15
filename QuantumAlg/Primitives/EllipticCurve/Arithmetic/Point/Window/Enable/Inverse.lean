/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Program
import all QuantumAlg.Components.Encoded.BitGates.Controlled.Permutation.Parallel.Program

/-!
# Exact operator equality of the original enable word and its reverse

Both actual gate lists realize the same toggle on the complete original
binary bank. Completeness therefore identifies their entire operators,
including phase, on all inputs. Their actual syntax and resources remain
separate; no density-matrix equivalence replaces this operator equality.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Enable

noncomputable section

/-- The original forward and reversed lists have precisely the same complete physical operator. -/
lemma enable_program_eq_inverse_matrix (capacity : Nat) (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (environment : OracleModel.empty.Interpretation) :
    (program capacity stream width bounded).matrix environment =
      (inverseProgram capacity stream width bounded).matrix environment :=
  EncodedBit.PermutationParallel.matrix_eq_of_realizes (encoding_surjective capacity)
    (QubitLayout.canonical (encoding capacity).width) .empty
    (program capacity stream width bounded) (inverseProgram capacity stream width bounded)
    (step capacity stream width bounded) environment
    (program_realizes capacity stream width bounded environment)
    (inverseProgram_realizes capacity stream width bounded environment)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Enable
