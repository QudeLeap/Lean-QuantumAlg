/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Even.Suffix

/-! # Literal signed suffixes controlled by the original low target bit -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

/-- Membership carries the strict wire bound for the low-bit control. -/
lemma evenSuffix_fits (params : Parameters) (odd : complement params % 2 = 1)
    (t : { t // t ∈ terms params }) : width params - t.val.2 < width params := by
  have positive := terms_pos params odd t.property
  have wide := atLeastTwo params
  omega

/-- The original low target bit controls the signed, dirty-work-restoring traversal. -/
def evenSignedSuffixGates (params : Parameters) (odd : complement params % 2 = 1)
    (t : { t // t ∈ terms params }) : List (GateSpec (encoding params)) :=
  let forward := evenSuffixGates params (width params - t.val.2) (evenSuffix_fits params odd t)
  if t.val.1 then forward else forward.reverse

def evenFamilyGates (params : Parameters) (odd : complement params % 2 = 1) :
    List (GateSpec (encoding params)) :=
  (terms params).attach.flatMap (evenSignedSuffixGates params odd)

def evenFamilyProgram (params : Parameters) (odd : complement params % 2 = 1) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding params).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (evenFamilyGates params odd)

def evenFamilyStep (params : Parameters) (odd : complement params % 2 = 1) :
    Registers params → Registers params :=
  stepList (evenFamilyGates params odd)

lemma evenFamilyGates_step (params : Parameters) (odd : complement params % 2 = 1)
    (state : Registers params) :
    stepList (evenFamilyGates params odd) state = evenFamilyStep params odd state := rfl

lemma evenFamily_realizes (params : Parameters) (odd : complement params % 2 = 1)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding params) (evenFamilyProgram params odd) environment
      (evenFamilyStep params odd) :=
  realizesList_congrStep (QubitLayout.canonical _) .empty (evenFamilyGates params odd)
    (evenFamilyGates_step params odd) environment

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
