/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Correctness
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Degenerate

/-!
# Complete native odd-modulus sparse doubling without a fixed endpoint width

All branching uses public arithmetic parameters. Modulus one executes identity.
Complement one executes the actual target rotation. Every other case executes
the full correction, carry and dirty-work cleanup on the original frame.
The generated expansion accepts spare capacity and combines paired unit terms
before selecting suffixes controlled by the low bit.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

private lemma nontrivial_of_not_one (params : Parameters) (notOne : modulus params ≠ 1) :
    1 < modulus params := by
  have positive := modulus_positive params
  omega

/-- Literal native instructions on the original frame, selected only by public parameters. -/
def doublingGates (params : Parameters) (odd : modulus params % 2 = 1) :
    List (GateSpec (encoding params)) :=
  if modulusOne : modulus params = 1 then []
  else if complementOne : complement params = 1 then rotationGates params
  else nondegenerateGates params odd
    (Cleanup.certificate_of_nondegenerate params odd
      (nontrivial_of_not_one params modulusOne) complementOne)

def doublingProgram (params : Parameters) (odd : modulus params % 2 = 1) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding params).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (doublingGates params odd)

def doublingStep (params : Parameters) (odd : modulus params % 2 = 1) :
    Registers params → Registers params := stepList (doublingGates params odd)

def inverseDoublingGates (params : Parameters) (odd : modulus params % 2 = 1) :
    List (GateSpec (encoding params)) := (doublingGates params odd).reverse

/-- Full-label native realization preserves all phases and arbitrary Reference extensions. -/
lemma doubling_realizes (params : Parameters) (odd : modulus params % 2 = 1)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding params) (doublingProgram params odd) environment
      (doublingStep params odd) :=
  realizesList (QubitLayout.canonical _) .empty (doublingGates params odd) environment

/-- The same complete literal list in reverse restores every physical label. -/
lemma inverseDoubling_doubling (params : Parameters) (odd : modulus params % 2 = 1)
    (state : Registers params) :
    stepList (inverseDoublingGates params odd) (doublingStep params odd state) = state :=
  stepList_reverse_stepList (doublingGates params odd) state

/-- Canonical targets, including zero and modulus one, are doubled with complete flag cleanup. -/
lemma doubling_clean_canonical (params : Parameters) (odd : modulus params % 2 = 1)
    (source target : Word params) (canonical : Canonical params target) :
    doublingStep params odd ((source, target), false) =
      ((source, doubledWord params target), false) := by
  by_cases modulusOne : modulus params = 1
  · simpa only [doublingStep, doublingGates, dite_eq_left modulusOne] using
      modulusOne_clean_canonical params modulusOne source target canonical
  · by_cases complementOne : complement params = 1
    · simpa only [doublingStep, doublingGates, dite_eq_right modulusOne,
        dite_eq_left complementOne] using
        complementOne_clean_canonical params complementOne odd source target canonical
    · let certificate := Cleanup.certificate_of_nondegenerate params odd
        (nontrivial_of_not_one params modulusOne) complementOne
      have actual :=
        (nondegenerateGates_step params odd certificate ((source, target), false)).trans
        (nondegenerate_clean_canonical params odd certificate source target canonical)
      simpa only [doublingStep, doublingGates, dite_eq_right modulusOne,
        dite_eq_right complementOne] using actual

/-- The literal native adjoint restores the same canonical source/target and clean flag. -/
lemma inverseDoubling_doubledWord (params : Parameters) (odd : modulus params % 2 = 1)
    (source target : Word params) (canonical : Canonical params target) :
    stepList (inverseDoublingGates params odd) ((source, doubledWord params target), false) =
      ((source, target), false) := by
  have inverse := inverseDoubling_doubling params odd ((source, target), false)
  exact (congrArg (stepList (inverseDoublingGates params odd))
    (doubling_clean_canonical params odd source target canonical).symm).trans inverse

/-- The executed branch's complete event pool is retained; no branch work is free. -/
lemma doubling_eventCost (params : Parameters) (odd : modulus params % 2 = 1) :
    (doublingProgram params odd).eventCost =
      if modulusOne : modulus params = 1 then 0
      else if complementOne : complement params = 1 then (rotationProgram params).eventCost
      else (nondegenerateProgram params odd
        (Cleanup.certificate_of_nondegenerate params odd
          (nontrivial_of_not_one params modulusOne) complementOne)).eventCost := by
  by_cases modulusOne : modulus params = 1
  · simp only [doublingProgram, doublingGates, dite_eq_left modulusOne, programList,
      UnitaryCircuit.identity_eventCost]
  · by_cases complementOne : complement params = 1
    · simp only [doublingProgram, doublingGates, dite_eq_right modulusOne,
        dite_eq_left complementOne, rotationProgram]
    · simp only [doublingProgram, doublingGates, dite_eq_right modulusOne,
        dite_eq_right complementOne, nondegenerateProgram]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
