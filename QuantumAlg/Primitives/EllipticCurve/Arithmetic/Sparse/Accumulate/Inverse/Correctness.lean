/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Inverse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Inverse.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Correctness

/-! # Actual subtract-product action of the complete native MAC adjoint -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate.Inverse

noncomputable section

open QuantumAlg.EncodedBit Horner

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Saved : Type} (saved : BinaryLabelEncoding Saved)
  (multiplier : (RetainedMultiplier params) saved) (outer : EncodedBit saved)
  (outerMultiplier : ∀ index,
    ((operandSavedBit params) saved outer).wire ≠
      ((operandMultiplierBit params) saved (.retained (multiplier.bits index))).wire)

private lemma inverse_of_forward {count : Nat} {layout : QuantumLayout count}
    (first inverse : UnitaryCircuit AlgorithmGate.model .empty layout)
    (environment : OracleModel.empty.Interpretation)
    (inverseLaw : inverse.matrix environment = (first.matrix environment)⁻¹)
    (initial final : NormalizedVector layout.register)
    (actual : first.applyNormalized environment initial = final) :
    inverse.applyNormalized environment final = initial :=
  (congrArg (inverse.applyNormalized environment) actual).symm.trans
    (UnitaryCircuit.Realizes.dagger_applyNormalized_applyNormalized first inverse inverseLaw
      initial)

lemma program_image (environment : OracleModel.empty.Interpretation) (source target : (Word params))
    (sourceCanonical : (Canonical params) source) (targetCanonical : (Canonical params) target)
        (retained : Saved) :
    ((program params odd) saved multiplier outer outerMultiplier).applyNormalized environment
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
          (((operandEncoding params) saved).encode
            ((((source, (accumulatedWord params) source (multiplier.value retained) target
              (outer.get retained)), false), (false, false)), retained)))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        (((operandEncoding params) saved).encode
          ((((source, target), false), (false, false)), retained))) :=
  inverse_of_forward ((Accumulate.program params odd) saved multiplier outer outerMultiplier)
    ((program params odd) saved multiplier outer outerMultiplier) environment
    ((matrix_inverse params odd) saved multiplier outer outerMultiplier environment) _ _
    ((Accumulate.program_canonical params odd) saved multiplier outer outerMultiplier environment
        source target
      sourceCanonical targetCanonical retained)

/-- Every original canonical accumulator is admitted; the selected product is subtracted
and the source, saved multiplier, entire caller frame and all clean bits are restored. -/
lemma program_canonical (environment : OracleModel.empty.Interpretation) (source target : (Word
    params))
    (sourceCanonical : (Canonical params) source) (targetCanonical : (Canonical params) target)
        (retained : Saved) :
    ((program params odd) saved multiplier outer outerMultiplier).applyNormalized environment
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
          (((operandEncoding params) saved).encode
            ((((source, target), false), (false, false)), retained)))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        (((operandEncoding params) saved).encode
          ((((source, (differenceWord params) source (multiplier.value retained) target
            (outer.get retained)), false), (false, false)), retained))) := by
  have image := (program_image params odd) saved multiplier outer outerMultiplier environment source
    ((differenceWord params) source (multiplier.value retained) target (outer.get retained))
        sourceCanonical
    ((differenceWord_canonical params) source (multiplier.value retained) target (outer.get
        retained)
      targetCanonical) retained
  have actual := (accumulated_difference params) source (multiplier.value retained) target
    (outer.get retained) targetCanonical
  have inputMatch := congrArg (fun result : (Word params) =>
    ((program params odd) saved multiplier outer outerMultiplier).applyNormalized environment
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        (((operandEncoding params) saved).encode
          ((((source, result), false), (false, false)), retained))))) actual
  exact inputMatch.symm.trans image

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate.Inverse
