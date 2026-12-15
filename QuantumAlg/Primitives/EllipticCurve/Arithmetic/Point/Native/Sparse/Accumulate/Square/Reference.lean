/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Accumulate.Square.Program
import all QuantumAlg.Core.Base.Tensor.Certified

/-!
# Actual negative square beside the complete point complement and Reference

The same physically placed native program acts on arbitrary coherent sums
of admitted original source and accumulator words. The original copy word
is zero again, the source and every retained capacity bit return unchanged,
and the external Reference remains in the same complete output ket.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
namespace SparseAccumulate.Square

noncomputable section

open QuantumAlg.EncodedBit
open scoped BigOperators

variable (params : Sparse.Parameters) {capacity : Nat}
  (within : Sparse.width params ≤ capacity) (ports : PortAssignment)

/-- Reconstruct the entire physical point frame from the actual operand and complement data. -/
def frame (source target : Sparse.Word params) (retained : Placement.Rest within ports) :
    Frame.Raw capacity :=
  (Placement.layout within ports).grouping.symm
    (((((source, target), false), (false, false)), (Sparse.Horner.zeroWord params, retained)))

variable (odd : Sparse.modulus params % 2 = 1)
  (outer : EncodedBit (Placement.restEncoding within ports))

def referenceOperator (environment : OracleModel.empty.Interpretation) (Reference : Register) :
    HilbertOperator
      ((QubitLayout.canonical (Frame.encoding capacity).width).toQuantum.register.prod Reference) :=
  UnitaryOperator.prodTensor ((program params within ports odd outer).matrix environment)
    (1 : UnitaryOperator Reference)

/-- Every actual admitted point column preserves all Reference correlations with exact phase. -/
lemma point_sparse_square_reference_ket (environment : OracleModel.empty.Interpretation)
    (source target : Sparse.Word params) (sourceCanonical : Sparse.Canonical params source)
    (targetCanonical : Sparse.Canonical params target) (retained : Placement.Rest within ports)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (referenceOperator params within ports odd outer environment Reference)
      (NormalizedVector.ket
        (R := (QubitLayout.canonical
          (Frame.encoding capacity).width).toQuantum.register.prod Reference)
        ((QubitLayout.canonical _).basisEquiv.symm
          ((Frame.encoding capacity).encode (frame params within ports source target retained)),
            reference)).vec =
      (NormalizedVector.ket
        (R := (QubitLayout.canonical
          (Frame.encoding capacity).width).toQuantum.register.prod Reference)
        ((QubitLayout.canonical _).basisEquiv.symm
          ((Frame.encoding capacity).encode
            (frame params within ports source
              (Sparse.Accumulate.Inverse.differenceWord params source source target
                (outer.get retained)) retained)), reference)).vec := by
  have actual := congrArg NormalizedVector.vec
    (point_sparse_square_grouped_ket params within ports odd outer environment source target
      sourceCanonical targetCanonical retained)
  change UnitaryOperator.applyVec ((program params within ports odd outer).matrix environment)
    (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
      ((Frame.encoding capacity).encode
        (frame params within ports source target retained)))).vec = _
      at actual
  change (UnitaryOperator.prodTensor ((program params within ports odd outer).matrix environment)
    (1 : UnitaryOperator Reference)).applyVec _ = _
  rw [← HilbertVector.prodTensor_ket, UnitaryOperator.prodTensor_applyVec_prodTensor,
    actual, UnitaryOperator.one_applyVec, HilbertVector.prodTensor_ket]
  rfl

/-- Coherent source, accumulator, selector and complete complement remain jointly correlated. -/
lemma point_sparse_square_coherent_reference (environment : OracleModel.empty.Interpretation)
    {Reference : Register} {Index : Type} [Fintype Index]
    (source target : Index → Sparse.Word params)
    (sourceCanonical : ∀ index, Sparse.Canonical params (source index))
    (targetCanonical : ∀ index, Sparse.Canonical params (target index))
    (retained : Index → Placement.Rest within ports) (reference : Index → Reference.Index)
    (amplitude : Index → ℂ) :
    HilbertOperator.applyVec
      (referenceOperator params within ports odd outer environment Reference)
      (∑ index, amplitude index •
        (NormalizedVector.ket
          (R := (QubitLayout.canonical
            (Frame.encoding capacity).width).toQuantum.register.prod Reference)
          ((QubitLayout.canonical _).basisEquiv.symm
            ((Frame.encoding capacity).encode
              (frame params within ports (source index) (target index) (retained index))),
                reference index)).vec) =
      ∑ index, amplitude index •
        (NormalizedVector.ket
          (R := (QubitLayout.canonical
            (Frame.encoding capacity).width).toQuantum.register.prod Reference)
          ((QubitLayout.canonical _).basisEquiv.symm
            ((Frame.encoding capacity).encode
              (frame params within ports (source index)
                (Sparse.Accumulate.Inverse.differenceWord params (source index) (source index)
                  (target index) (outer.get (retained index))) (retained index))),
                    reference index)).vec := by
  rw [HilbertOperator.applyVec_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [HilbertOperator.applyVec_smul,
    point_sparse_square_reference_ket params within ports odd outer environment
      (source index) (target index) (sourceCanonical index) (targetCanonical index)
      (retained index) (reference index)]

end
end SparseAccumulate.Square
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
