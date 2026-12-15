/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Finish.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Labels
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Value

/-!
# Independent numerical words after the third query, square and selected multiplication

The result contains only two finite words and the actual next normal flag.
Its computation reads the original stored table and original numerical
input. It contains no quantum state, code, matrix or execution certificate.
-/



namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

structure ThirdMultiplicationNumbers (capacity : Nat) where
  x : Fin (2 ^ capacity)
  y : Fin (2 ^ capacity)
  normal : Bool

/-- The genuine finite multiplication result uses only original numerical words and geometry. -/
def finiteMultiplicationNumbers (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (input numerator : Fin (2 ^ capacity)) (control work : Bool) (address : Address) :
    ThirdMultiplicationNumbers capacity :=
  let selected := Control.digitEnabled capacity stream width bounded
    (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
      seedWithin input numerator (control, (false, work)), (address, 0)) &&
      !decide (input = 0)
  { x := input
    y := if selected then
      Call.Sparse.Multiplication.product params within input numerator else numerator
    normal := selected }

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)

/-- Original stored-column arithmetic and the original digit determine the full finite result. -/
def thirdMultiplicationNumbers (store : Store ctx) (data : CanonicalInput params capacity) :
    ThirdMultiplicationNumbers capacity :=
  finiteMultiplicationNumbers params (capacity := capacity)
    physical.within physical.inversionWithin physical.stream physical.width physical.widthBound
    (thirdSquareResultWord physical source store data.input data.numerator
      (data.control, (false, data.work)) data.address)
    data.numerator data.control data.work data.address

lemma thirdMultiplicationNumbers_x_lt (store : Store ctx) (data : CanonicalInput params capacity) :
    (thirdMultiplicationNumbers physical source store data).x.val <
      Arithmetic.Sparse.modulus params :=
  input_thirdSquareResultWord_lt physical source store data.input data.numerator
    (data.control, (false, data.work)) data.address data.inputBound

lemma thirdMultiplicationNumbers_y_lt (store : Store ctx) (data : CanonicalInput params capacity) :
    (thirdMultiplicationNumbers physical source store data).y.val <
      Arithmetic.Sparse.modulus params := by
  unfold thirdMultiplicationNumbers finiteMultiplicationNumbers
  dsimp only
  split_ifs
  · exact Call.Sparse.Multiplication.sparse_multiplication_product_lt params physical.within _ _
  · exact data.numeratorBound

/-- The first finite output is exactly the original independent third-query square prediction. -/
lemma thirdMultiplicationNumbers_x_eq (store : Store ctx) (data : CanonicalInput params capacity) :
    (thirdMultiplicationNumbers physical source store data).x =
      thirdSquareResultWord physical source store data.input data.numerator
        (data.control, (false, data.work)) data.address := rfl

/-- The same original digit and this finite X determine the literal next N value. -/
lemma thirdMultiplicationNumbers_normal_eq
    (store : Store ctx) (data : CanonicalInput params capacity) :
    (thirdMultiplicationNumbers physical source store data).normal =
      (Control.digitEnabled capacity physical.stream physical.width physical.widthBound
        (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
          physical.inversionWithin (thirdMultiplicationNumbers physical source store data).x
          data.numerator (data.control, (false, data.work)), (data.address, 0)) &&
        !decide ((thirdMultiplicationNumbers physical source store data).x = 0)) := rfl

/-- The finite Y is the original selected modular product, without an operator projection. -/
lemma thirdMultiplicationNumbers_y_eq (store : Store ctx) (data : CanonicalInput params capacity) :
    (thirdMultiplicationNumbers physical source store data).y =
      if (thirdMultiplicationNumbers physical source store data).normal then
        Call.Sparse.Multiplication.product params physical.within
          (thirdMultiplicationNumbers physical source store data).x data.numerator
      else data.numerator := rfl

/-- Reusing the computed X in this same finite calculation gives the original numerical result. -/
lemma thirdMultiplicationNumbers_recomputed (store : Store ctx)
    (data : CanonicalInput params capacity) :
    finiteMultiplicationNumbers params (capacity := capacity)
        physical.within physical.inversionWithin physical.stream physical.width physical.widthBound
        (thirdMultiplicationNumbers physical source store data).x
        data.numerator data.control data.work data.address =
      thirdMultiplicationNumbers physical source store data := rfl

/-- The actual finite producer supplies the original-domain input of the next Call. -/
def thirdMultiplicationInput (store : Store ctx) (data : CanonicalInput params capacity) :
    CanonicalInput params capacity :=
  let numbers := thirdMultiplicationNumbers physical source store data
  { input := numbers.x
    numerator := data.numerator
    control := data.control
    work := data.work
    address := data.address
    inputBound := thirdMultiplicationNumbers_x_lt physical source store data
    numeratorBound := data.numeratorBound }

/-- This is the same independent finite result when the actual next input record is used. -/
lemma thirdMultiplicationInput_result (store : Store ctx) (data : CanonicalInput params capacity) :
    let current := thirdMultiplicationInput physical source store data
    finiteMultiplicationNumbers params (capacity := capacity)
        physical.within physical.inversionWithin physical.stream physical.width physical.widthBound
        current.input current.numerator current.control current.work current.address =
      thirdMultiplicationNumbers physical source store data := rfl

/-- The actual finite input producer gives exactly the original complete numerical label. -/
lemma thirdMultiplicationInput_final_label (store : Store ctx)
    (data : CanonicalInput params capacity) :
    let current := thirdMultiplicationInput physical source store data
    let result := finiteMultiplicationNumbers params (capacity := capacity)
      physical.within physical.inversionWithin physical.stream physical.width physical.widthBound
      current.input current.numerator current.control current.work current.address
    seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
        result.x result.y (current.control, (result.normal, current.work)) current.address =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
        (thirdMultiplicationNumbers physical source store data).x
        (thirdMultiplicationNumbers physical source store data).y
        (data.control, ((thirdMultiplicationNumbers physical source store data).normal,
          data.work)) data.address := by
  rfl

/-- Finite output transport commutes with the original full Reference-vector encoding. -/
lemma thirdMultiplicationInput_scaled_vector (store : Store ctx)
    (data : CanonicalInput params capacity) (coefficient : ℂ)
    {Reference : Register} (reference : Reference.Index) :
    let current := thirdMultiplicationInput physical source store data
    let result := finiteMultiplicationNumbers params (capacity := capacity)
      physical.within physical.inversionWithin physical.stream physical.width physical.widthBound
      current.input current.numerator current.control current.work current.address
    coefficient • Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
          result.x result.y (current.control, (result.normal, current.work)) current.address)
        (Reference := Reference) reference =
      coefficient • Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
          (thirdMultiplicationNumbers physical source store data).x
          (thirdMultiplicationNumbers physical source store data).y
          (data.control, ((thirdMultiplicationNumbers physical source store data).normal,
            data.work)) data.address)
        (Reference := Reference) reference := by
  rfl

end

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

/-- The complete measured multiplication's finite result supplies the next numerical input. -/
def thirdMultiplicationOutput {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (source : Inputs capacity ctx) (store : Store ctx) (data : CanonicalInput params capacity) :
    Finish.WordInputs params capacity :=
  let numbers := thirdMultiplicationNumbers physical source store data
  { input := numbers.x
    numerator := numbers.y
    flags := (data.control, (numbers.normal, data.work))
    address := data.address
    seedWithin := physical.inversionWithin
    inputBound := thirdMultiplicationNumbers_x_lt physical source store data
    numeratorBound := thirdMultiplicationNumbers_y_lt physical source store data }

/-- The finite output record gives exactly the already proved full numerical label. -/
lemma thirdMultiplicationOutput_label
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    (store : Store ctx) (data : CanonicalInput params capacity) :
    let output := thirdMultiplicationOutput physical source store data
    seededQueryRaw (Arithmetic.Sparse.modulus params) capacity output.seedWithin
        output.input output.numerator output.flags output.address =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
        (thirdMultiplicationNumbers physical source store data).x
        (thirdMultiplicationNumbers physical source store data).y
        (data.control, ((thirdMultiplicationNumbers physical source store data).normal,
          data.work)) data.address := rfl

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
