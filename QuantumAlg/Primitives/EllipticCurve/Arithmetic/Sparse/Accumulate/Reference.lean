/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Correctness
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Square.Program
import all QuantumAlg.Core.Base.Tensor.Certified

/-! # Coherent sparse multiply-accumulate and square subtraction beside a Reference -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate

noncomputable section

open QuantumAlg.EncodedBit Horner
open scoped BigOperators

/-- Lift a basis action through the identity on an arbitrary caller register. -/
private lemma with_reference_ket {System Reference : Register} (op : UnitaryOperator System)
    {input output : System.Index} (reference : Reference.Index)
    (action : op.applyVec (NormalizedVector.ket (R := System) input).vec =
      (NormalizedVector.ket (R := System) output).vec) :
    (UnitaryOperator.prodTensor op (1 : UnitaryOperator Reference)).applyVec
        (NormalizedVector.ket (R := System.prod Reference) (input, reference)).vec =
      (NormalizedVector.ket (R := System.prod Reference) (output, reference)).vec := by
  rw [← HilbertVector.prodTensor_ket, UnitaryOperator.prodTensor_applyVec_prodTensor,
    action, UnitaryOperator.one_applyVec, HilbertVector.prodTensor_ket]

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Saved : Type} (saved : BinaryLabelEncoding Saved)
  (multiplier : RetainedMultiplier params saved) (outer : EncodedBit saved)
  (outerMultiplier : ∀ index,
    (operandSavedBit params saved outer).wire ≠
      (operandMultiplierBit params saved (.retained (multiplier.bits index))).wire)

def referenceOperator (environment : OracleModel.empty.Interpretation) (Reference : Register) :
    HilbertOperator
      ((QubitLayout.canonical (operandEncoding params saved).width).toQuantum.register.prod
        Reference) :=
  UnitaryOperator.prodTensor
    ((program params odd saved multiplier outer outerMultiplier).matrix environment)
    (1 : UnitaryOperator Reference)

lemma reference_ket (environment : OracleModel.empty.Interpretation) (source target : Word params)
    (sourceCanonical : Canonical params source) (targetCanonical : Canonical params target)
    (retained : Saved)
    {Reference : Register} (reference : Reference.Index) :
    (referenceOperator params odd saved multiplier outer outerMultiplier environment
      Reference).applyVec
        (NormalizedVector.ket
          (R := (QubitLayout.canonical (operandEncoding params saved).width).toQuantum.register.prod
            Reference)
          ((QubitLayout.canonical _).basisEquiv.symm ((operandEncoding params saved).encode
            ((((source, target), false), (false, false)), retained)), reference)).vec =
      (NormalizedVector.ket
        (R := (QubitLayout.canonical (operandEncoding params saved).width).toQuantum.register.prod
          Reference)
        ((QubitLayout.canonical _).basisEquiv.symm ((operandEncoding params saved).encode
          ((((source, accumulatedWord params source (multiplier.value retained) target
            (outer.get retained)), false), (false, false)), retained)), reference)).vec := by
  apply with_reference_ket
    ((program params odd saved multiplier outer outerMultiplier).matrix environment) reference
  exact congrArg NormalizedVector.vec
    (program_canonical params odd saved multiplier outer outerMultiplier environment source target
      sourceCanonical targetCanonical retained)

/-- Source, multiplier, arbitrary accumulator and caller correlations
all have the exact MAC action. -/
lemma coherent_reference (environment : OracleModel.empty.Interpretation)
    {Reference : Register} {Index : Type} [Fintype Index]
    (source target : Index → Word params)
    (sourceCanonical : ∀ index, Canonical params (source index))
    (targetCanonical : ∀ index, Canonical params (target index)) (retained : Index → Saved)
    (reference : Index → Reference.Index) (amplitude : Index → ℂ) :
    (referenceOperator params odd saved multiplier outer outerMultiplier environment
      Reference).applyVec
        (∑ index, amplitude index •
          (NormalizedVector.ket
            (R := (QubitLayout.canonical
              (operandEncoding params saved).width).toQuantum.register.prod
              Reference)
            ((QubitLayout.canonical _).basisEquiv.symm ((operandEncoding params saved).encode
              ((((source index, target index), false), (false, false)), retained index)),
                reference index)).vec) =
      ∑ index, amplitude index •
        (NormalizedVector.ket
          (R := (QubitLayout.canonical (operandEncoding params saved).width).toQuantum.register.prod
            Reference)
          ((QubitLayout.canonical _).basisEquiv.symm ((operandEncoding params saved).encode
            ((((source index, accumulatedWord params (source index)
              (multiplier.value (retained index))
              (target index) (outer.get (retained index))), false), (false, false)),
                retained index)), reference index)).vec := by
  rw [HilbertOperator.applyVec_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [HilbertOperator.applyVec_smul,
    reference_ket params odd saved multiplier outer outerMultiplier environment
      (source index) (target index)
      (sourceCanonical index) (targetCanonical index) (retained index) (reference index)]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate.Square

noncomputable section

open QuantumAlg.EncodedBit Horner
open scoped BigOperators

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Rest : Type} (rest : BinaryLabelEncoding Rest) (outer : EncodedBit rest)

def referenceOperator (environment : OracleModel.empty.Interpretation) (Reference : Register) :
    HilbertOperator ((QubitLayout.canonical
      (operandEncoding params (savedEncoding params rest)).width).toQuantum.register.prod
        Reference) :=
  UnitaryOperator.prodTensor ((program params odd rest outer).matrix environment)
    (1 : UnitaryOperator Reference)

lemma reference_ket (environment : OracleModel.empty.Interpretation) (source target : Word params)
    (sourceCanonical : Canonical params source) (targetCanonical : Canonical params target)
    (retained : Rest)
    {Reference : Register} (reference : Reference.Index) :
    (referenceOperator params odd rest outer environment Reference).applyVec
        (NormalizedVector.ket
          (R := (QubitLayout.canonical
            (operandEncoding params (savedEncoding params rest)).width).toQuantum.register.prod
              Reference)
          ((QubitLayout.canonical _).basisEquiv.symm
            ((operandEncoding params (savedEncoding params rest)).encode
              ((((source, target), false), (false, false)), (zeroWord params, retained))),
              reference)).vec =
      (NormalizedVector.ket
        (R := (QubitLayout.canonical
          (operandEncoding params (savedEncoding params rest)).width).toQuantum.register.prod
            Reference)
        ((QubitLayout.canonical _).basisEquiv.symm
          ((operandEncoding params (savedEncoding params rest)).encode
            ((((source, Inverse.differenceWord params source source target
              (outer.get retained)), false),
              (false, false)), (zeroWord params, retained))), reference)).vec := by
  apply with_reference_ket
    ((program params odd rest outer).matrix environment) reference
  exact congrArg NormalizedVector.vec
    (program_canonical params odd rest outer environment source target sourceCanonical
      targetCanonical retained)

/-- The existing copy word is cleared beside all source, accumulator,
selector and Ref correlations. -/
lemma coherent_reference (environment : OracleModel.empty.Interpretation)
    {Reference : Register} {Index : Type} [Fintype Index]
    (source target : Index → Word params)
    (sourceCanonical : ∀ index, Canonical params (source index))
    (targetCanonical : ∀ index, Canonical params (target index)) (retained : Index → Rest)
    (reference : Index → Reference.Index) (amplitude : Index → ℂ) :
    (referenceOperator params odd rest outer environment Reference).applyVec
        (∑ index, amplitude index •
          (NormalizedVector.ket
            (R := (QubitLayout.canonical
              (operandEncoding params (savedEncoding params rest)).width).toQuantum.register.prod
                Reference)
            ((QubitLayout.canonical _).basisEquiv.symm
              ((operandEncoding params (savedEncoding params rest)).encode
                ((((source index, target index), false), (false, false)),
                  (zeroWord params, retained index))), reference index)).vec) =
      ∑ index, amplitude index •
        (NormalizedVector.ket
          (R := (QubitLayout.canonical
            (operandEncoding params (savedEncoding params rest)).width).toQuantum.register.prod
              Reference)
          ((QubitLayout.canonical _).basisEquiv.symm
            ((operandEncoding params (savedEncoding params rest)).encode
              ((((source index, Inverse.differenceWord params (source index) (source index)
                (target index) (outer.get (retained index))), false), (false, false)),
                  (zeroWord params, retained index))), reference index)).vec := by
  rw [HilbertOperator.applyVec_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [HilbertOperator.applyVec_smul,
    reference_ket params odd rest outer environment (source index) (target index)
      (sourceCanonical index) (targetCanonical index) (retained index) (reference index)]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate.Square
