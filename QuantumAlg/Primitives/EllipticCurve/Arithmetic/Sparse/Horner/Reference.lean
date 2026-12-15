/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Product
import all QuantumAlg.Core.Base.Tensor.Certified

/-! # Entire actual quantum-operand Horner multiplication beside an arbitrary Reference -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner

noncomputable section

open QuantumAlg.EncodedBit
open scoped BigOperators

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Saved : Type} (saved : BinaryLabelEncoding Saved)
  (multiplier : QuantumMultiplier params saved) (outer : EncodedBit saved)
  (outerMultiplier : ∀ index,
    (operandSavedBit params saved outer).wire ≠
      (operandMultiplierBit params saved (multiplier.ports index)).wire)

/-- The actual full native matrix tensored with identity on the external Reference. -/
def referenceOperator (environment : OracleModel.empty.Interpretation) (Reference : Register) :
    HilbertOperator
      ((QubitLayout.canonical (operandEncoding params saved).width).toQuantum.register.prod
        Reference) :=
  UnitaryOperator.prodTensor
    ((cleanProgram params odd saved multiplier outer outerMultiplier).matrix environment)
    (1 : UnitaryOperator Reference)

lemma reference_ket (environment : OracleModel.empty.Interpretation)
    (source : Word params) (canonical : Canonical params source) (retained : Saved)
    {Reference : Register} (reference : Reference.Index) :
    (referenceOperator params odd saved multiplier outer outerMultiplier environment
      Reference).applyVec
        (NormalizedVector.ket
          (R := (QubitLayout.canonical (operandEncoding params saved).width).toQuantum.register.prod
            Reference)
          ((QubitLayout.canonical _).basisEquiv.symm ((operandEncoding params saved).encode
            ((((source, zeroWord params), false), (false, false)), retained)), reference)).vec =
      (NormalizedVector.ket
        (R := (QubitLayout.canonical (operandEncoding params saved).width).toQuantum.register.prod
          Reference)
        ((QubitLayout.canonical _).basisEquiv.symm ((operandEncoding params saved).encode
          ((((source, productWord params source (multiplier.value source retained)
            (outer.get retained)), false), (false, false)), retained)), reference)).vec := by
  have actual := congrArg NormalizedVector.vec
    (cleanProgram_product params odd saved multiplier outer outerMultiplier environment
      source canonical retained)
  change UnitaryOperator.applyVec
    ((cleanProgram params odd saved multiplier outer outerMultiplier).matrix environment)
    (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
      ((operandEncoding params saved).encode
        ((((source, zeroWord params), false), (false, false)), retained)))).vec = _ at actual
  change (UnitaryOperator.prodTensor
    ((cleanProgram params odd saved multiplier outer outerMultiplier).matrix environment)
      (1 : UnitaryOperator Reference)).applyVec _ = _
  rw [← HilbertVector.prodTensor_ket, UnitaryOperator.prodTensor_applyVec_prodTensor,
    actual, UnitaryOperator.one_applyVec, HilbertVector.prodTensor_ket]

/-- Arbitrary quantum operand, selector, caller and external-Reference correlations are retained. -/
lemma coherent_reference (environment : OracleModel.empty.Interpretation)
    {Reference : Register} {Index : Type} [Fintype Index]
    (source : Index → Word params) (canonical : ∀ index, Canonical params (source index))
    (retained : Index → Saved) (reference : Index → Reference.Index) (amplitude : Index → ℂ) :
    (referenceOperator params odd saved multiplier outer outerMultiplier environment
      Reference).applyVec
        (∑ index, amplitude index •
          (NormalizedVector.ket
            (R :=
              (QubitLayout.canonical (operandEncoding params saved).width).toQuantum.register.prod
                Reference)
            ((QubitLayout.canonical _).basisEquiv.symm ((operandEncoding params saved).encode
              ((((source index, zeroWord params), false), (false, false)), retained index)),
                reference index)).vec) =
      ∑ index, amplitude index •
        (NormalizedVector.ket
          (R := (QubitLayout.canonical (operandEncoding params saved).width).toQuantum.register.prod
            Reference)
          ((QubitLayout.canonical _).basisEquiv.symm ((operandEncoding params saved).encode
            ((((source index, productWord params (source index)
              (multiplier.value (source index) (retained index)) (outer.get (retained index))),
                false), (false, false)), retained index)), reference index)).vec := by
  rw [HilbertOperator.applyVec_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [HilbertOperator.applyVec_smul,
    reference_ket params odd saved multiplier outer outerMultiplier environment (source index)
      (canonical index) (retained index) (reference index)]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner
