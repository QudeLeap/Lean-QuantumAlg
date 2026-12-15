/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.GateSpec
import all QuantumAlg.Components.Encoded.BitGates.Controlled.Permutation.Parallel.Program

/-!
# The literal reversed native word has the exact adjoint operator

The complete encoding covers the physical bank. The actual original word and
its reverse therefore multiply to the identity on every physical basis label,
with no arbitrary global phase or reachable-state restriction.
-/

namespace QuantumAlg.EncodedBit.GateSpec

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- Reversing these actual self-inverse bit gates gives their full physical adjoint. -/
lemma programList_reverse_matrix (onto : Function.Surjective encoding.encode)
    (physical : QubitLayout encoding.width) (oracles : OracleModel)
    (gates : List (GateSpec encoding)) (environment : oracles.Interpretation) :
    (programList physical oracles gates.reverse).matrix environment =
      star ((programList physical oracles gates).matrix environment) := by
  have pair := ((realizesList physical oracles gates environment).seq
    (realizesList physical oracles gates.reverse environment)).congrStep
      (stepList_reverse_stepList gates)
  have identity := UnitaryCircuit.Realizes.identityAt AlgorithmGate.model oracles
    encoding physical environment
  have product := PermutationParallel.matrix_eq_of_realizes onto physical oracles
    ((programList physical oracles gates).seq (programList physical oracles gates.reverse))
    (UnitaryCircuit.identity AlgorithmGate.model oracles physical.toQuantum) id environment
    pair identity
  rw [UnitaryCircuit.seq_matrix, UnitaryCircuit.identity_matrix] at product
  calc
    (programList physical oracles gates.reverse).matrix environment =
        (programList physical oracles gates.reverse).matrix environment *
          ((programList physical oracles gates).matrix environment *
            star ((programList physical oracles gates).matrix environment)) := by
      rw [Unitary.mul_star_self, mul_one]
    _ = ((programList physical oracles gates.reverse).matrix environment *
          (programList physical oracles gates).matrix environment) *
            star ((programList physical oracles gates).matrix environment) :=
      (mul_assoc _ _ _).symm
    _ = _ := by rw [product, one_mul]

end

end QuantumAlg.EncodedBit.GateSpec
