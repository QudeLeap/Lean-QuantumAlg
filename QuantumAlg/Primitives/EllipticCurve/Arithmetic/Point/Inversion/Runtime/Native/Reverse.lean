/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Controlled.Permutation.Parallel.Program

/-! # Exact phase-preserving inverse of a complete reversed actual native word -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.NativeReverse

noncomputable section

open QuantumAlg EncodedBit GateSpec

variable {Data : Type} (encoding : BinaryLabelEncoding Data)
    (onto : Function.Surjective encoding.encode) (physical : QubitLayout encoding.width)
    (oracles : OracleModel) (gates : List (GateSpec encoding))
    (environment : oracles.Interpretation)

include onto

/-- Exact normalized-ket realization fixes every full physical matrix column, including phase. -/
lemma programList_reverse_mul :
    (programList physical oracles gates.reverse).matrix environment *
      (programList physical oracles gates).matrix environment = 1 := by
  have actual : UnitaryCircuit.Realizes encoding
      ((programList physical oracles gates).seq
        (programList physical oracles gates.reverse)) environment id :=
    ((realizesList physical oracles gates environment).seq
      (realizesList physical oracles gates.reverse environment)).congrStep
        (fun state => stepList_reverse_stepList gates state)
  have same := PermutationParallel.matrix_eq_of_realizes onto physical oracles
    ((programList physical oracles gates).seq (programList physical oracles gates.reverse))
    (UnitaryCircuit.identity AlgorithmGate.model oracles physical.toQuantum) id environment
    actual (UnitaryCircuit.Realizes.identityAt AlgorithmGate.model oracles encoding physical
      environment)
  simpa only [UnitaryCircuit.seq_matrix, UnitaryCircuit.identity_matrix] using same

/-- Reversing the full lowered word gives the true inverse operator on every amplitude. -/
lemma programList_reverse_inverse :
    (programList physical oracles gates.reverse).matrix environment =
      ((programList physical oracles gates).matrix environment)⁻¹ := by
  exact eq_inv_of_mul_eq_one_left
    (programList_reverse_mul encoding onto physical oracles gates environment)

end

end Inversion.Runtime.NativeReverse

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
