/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Correctness

/-! # Actual selected modular-product output in the complete original Horner frame -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner

noncomputable section

open QuantumAlg.EncodedBit

def productWord (params : Parameters) (source multiplier : Word params) (selected : Bool) :
    Word params :=
  ⟨if selected then (multiplier.val * source.val) % modulus params else 0, by
    cases selected with
    | false => exact Nat.two_pow_pos (width params)
    | true => exact (Nat.mod_lt _ (modulus_positive params)).trans (modulus_lt_capacity params)⟩

lemma prefixWord_eq_product (params : Parameters) (source multiplier : Word params)
    (selected : Bool) :
    prefixWord params source multiplier selected (width params) =
      productWord params source multiplier selected :=
  Fin.ext (prefixWord_full params source multiplier selected)

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Saved : Type} (saved : BinaryLabelEncoding Saved)
  (multiplier : QuantumMultiplier params saved) (outer : EncodedBit saved)
  (outerMultiplier : ∀ index,
    (operandSavedBit params saved outer).wire ≠
      (operandMultiplierBit params saved (multiplier.ports index)).wire)

/-- Both outer branches have the literal product output, with all other original fields restored. -/
lemma clean_product (source : Word params) (canonical : Canonical params source)
    (retained : Saved) :
    cleanStep params odd saved multiplier outer outerMultiplier
        ((((source, zeroWord params), false), (false, false)), retained) =
      ((((source, productWord params source (multiplier.value source retained)
        (outer.get retained)), false), (false, false)), retained) :=
  (clean_canonical params odd saved multiplier outer outerMultiplier source canonical
    retained).trans
    (congrArg (fun result : Word params => ((((source, result), false), (false, false)), retained))
      (prefixWord_eq_product params source (multiplier.value source retained) (outer.get retained)))

/-- Actual native execution, without phase loss, produces the selected modular product. -/
lemma cleanProgram_product (environment : OracleModel.empty.Interpretation)
    (source : Word params) (canonical : Canonical params source) (retained : Saved) :
    (cleanProgram params odd saved multiplier outer outerMultiplier).applyNormalized environment
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
          ((operandEncoding params saved).encode
            ((((source, zeroWord params), false), (false, false)), retained)))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((operandEncoding params saved).encode
          ((((source, productWord params source (multiplier.value source retained)
            (outer.get retained)), false), (false, false)), retained))) :=
  ((clean_realizes params odd saved multiplier outer outerMultiplier environment).apply_encoded_ket
    _).trans
    (congrArg (fun state => NormalizedVector.ket
      ((QubitLayout.canonical _).basisEquiv.symm ((operandEncoding params saved).encode state)))
        (clean_product params odd saved multiplier outer outerMultiplier source canonical retained))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner
