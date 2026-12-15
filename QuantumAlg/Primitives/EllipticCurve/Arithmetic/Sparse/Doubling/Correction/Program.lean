/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Even.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Sparse.Program

/-! # Original low-bit CNOT followed by the full parameterized high-suffix correction -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling.Correction

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

private lemma reduction_low_ne (params : Parameters) :
    (reductionBit params).wire ≠ (targetLow params).wire := by
  intro same
  have positions := congrArg Fin.val same
  change width params + width params = width params + (width params - 1 - 0) at positions
  have positive := atLeastTwo params
  omega

def correctionGates (params : Parameters) : List (GateSpec (encoding params)) :=
  [.cnot (reductionBit params) (targetLow params) (reduction_low_ne params)] ++
    (terms params).flatMap (signedSuffixGates params)

def correctionProgram (params : Parameters) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (encoding params).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (correctionGates params)

def correctionStep (params : Parameters) (state : Registers params) : Registers params :=
  stepList ((terms params).flatMap (signedSuffixGates params))
    (cnotStep (reductionBit params) (targetLow params) state)

lemma correctionGates_step (params : Parameters) (state : Registers params) :
    stepList (correctionGates params) state = correctionStep params state := by
  simp only [correctionGates, stepList_append, stepList, step,
    correctionStep, id_eq]

lemma correction_realizes (params : Parameters)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding params) (correctionProgram params) environment
      (correctionStep params) :=
  realizesList_congrStep (QubitLayout.canonical _) .empty (correctionGates params)
    (correctionGates_step params) environment

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling.Correction
