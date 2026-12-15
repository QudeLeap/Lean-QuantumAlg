/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Rotation.Readout

/-!
# Actual canonical doubling in the modulus-one and complement-one cases

These branches retain the original whole frame. The former is a literal
identity; the latter is the already proved native rotation, with no cleanup
comparison or extra work bit. No small-modulus case uses classical solving.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

/-- Modulus one has only the zero canonical target, so its complete frame action is identity. -/
def modulusOneProgram (params : Parameters) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (encoding params).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty []

lemma modulusOne_realizes (params : Parameters)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding params) (modulusOneProgram params) environment id :=
  realizesList_congrStep (QubitLayout.canonical _) .empty [] (fun _ => rfl) environment

lemma modulusOne_clean_canonical (params : Parameters) (one : modulus params = 1)
    (source target : Word params) (canonical : Canonical params target) :
    stepList ([] : List (GateSpec (encoding params))) ((source, target), false) =
      ((source, doubledWord params target), false) := by
  have targetZero := canonical_eq_zero_of_modulus_one params one target canonical
  have targetValue : target.val = 0 := congrArg Fin.val targetZero
  have result : doubledWord params target = target := by
    apply Fin.ext
    change (2 * target.val) % modulus params = target.val
    rw [targetValue, Nat.mul_zero, Nat.zero_mod]
  change ((source, target), false) = ((source, doubledWord params target), false)
  rw [result]

lemma modulusOne_event_count (params : Parameters)
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty)) :
    ResourcePool.count focus (modulusOneProgram params).eventCost = 0 :=
  ResourcePool.count_zero focus

/-- Complement one uses only the original rotation, retaining its exact source and flag. -/
lemma complementOne_clean_canonical (params : Parameters) (one : complement params = 1)
    (odd : modulus params % 2 = 1) (source target : Word params)
    (canonical : Canonical params target) :
    stepList (rotationGates params) ((source, target), false) =
      ((source, doubledWord params target), false) := by
  let original : Registers params := ((source, target), false)
  have full := rotationGates_step params original
  have read := rotation_target_value params original
  have numeric := rotatedWord_eq_mod_of_complement_one params one odd target.val canonical
  have targetSame : (stepList (rotationGates params) original).1.2 =
      doubledWord params target := Fin.ext (read.trans numeric)
  have sourceSame : (stepList (rotationGates params) original).1.1 = source :=
    congrArg (fun state : Registers params => state.1.1) full
  have flagSame : (stepList (rotationGates params) original).2 = false :=
    congrArg (fun state : Registers params => state.2) full
  exact Prod.ext (Prod.ext sourceSame targetSame) flagSame

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
