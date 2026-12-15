/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Square.Copy
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Inverse.Correctness

/-!
# Paid original-word copy, inverse quantum MAC and complete copy restoration

The arbitrary original accumulator receives the selected negative square.
The existing original copy word is genuinely zero at entry and restored to
zero at exit. The source and the complete caller complement are retained.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate.Square

noncomputable section

open QuantumAlg.EncodedBit GateSpec Horner

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Rest : Type} (rest : BinaryLabelEncoding Rest) (outer : EncodedBit rest)

/-- The square (multiplier params) copy is an existing original word, never an allocation. -/
def program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical ((operandEncoding params) ((savedEncoding params)
        rest)).width).toQuantum :=
  UnitaryCircuit.seq ((copyProgram params) rest)
    (UnitaryCircuit.seq
      ((Inverse.program params odd) ((savedEncoding params) rest) ((multiplier params) rest)
          ((outerBit params) rest outer)
        ((outer_multiplier_ne params) rest outer)) ((uncopyProgram params) rest))

/-- Complete actual square subtraction admits every canonical original accumulator. -/
lemma program_canonical (environment : OracleModel.empty.Interpretation) (source target : (Word
    params))
    (sourceCanonical : (Canonical params) source) (targetCanonical : (Canonical params) target)
        (retained : Rest) :
    ((program params odd) rest outer).applyNormalized environment
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
          (((operandEncoding params) ((savedEncoding params) rest)).encode
            ((((source, target), false), (false, false)), ((zeroWord params), retained))))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        (((operandEncoding params) ((savedEncoding params) rest)).encode
          ((((source, (Inverse.differenceWord params) source source target (outer.get retained)),
              false),
            (false, false)), ((zeroWord params), retained)))) := by
  let ket := fun state => NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
    (((operandEncoding params) ((savedEncoding params) rest)).encode state))
  have copied : ((copyProgram params) rest).applyNormalized environment
      (ket ((((source, target), false), (false, false)), ((zeroWord params), retained))) =
        ket ((((source, target), false), (false, false)), (source, retained)) :=
    (((copy_realizes params) rest environment).apply_encoded_ket _).trans
      (congrArg ket ((copy_clean params) rest _ retained))
  have subtracted := (Inverse.program_canonical params odd) ((savedEncoding params) rest)
      ((multiplier params) rest)
    ((outerBit params) rest outer) ((outer_multiplier_ne params) rest outer) environment source
        target
    sourceCanonical targetCanonical (source, retained)
  have cleared : ((uncopyProgram params) rest).applyNormalized environment
      (ket ((((source, (Inverse.differenceWord params) source source target (outer.get
          retained)), false),
        (false, false)), (source, retained))) =
      ket ((((source, (Inverse.differenceWord params) source source target (outer.get retained)),
          false),
        (false, false)), ((zeroWord params), retained)) :=
    (((uncopy_realizes params) rest environment).apply_encoded_ket _).trans
      (congrArg ket ((uncopy_clean params) rest _ retained))
  exact UnitaryCircuit.applyNormalized_seq_of_eq copied
    (UnitaryCircuit.applyNormalized_seq_of_eq subtracted cleared)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate.Square
