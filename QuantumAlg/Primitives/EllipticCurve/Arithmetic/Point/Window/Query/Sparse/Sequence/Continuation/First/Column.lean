/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Canonical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Words

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Difference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Cleared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference

/-!
# The original good-domain first prefix returns the internally computed complete input

The original admissibility, represented row, actual paid paths and complete
Reference are unchanged. The accepted original first-two-query/full-Call/
inverse-enable column is transported only through its proved complete
finite output label. No child execution premise is supplied by the caller.
-/


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

private lemma first_difference_predicted_vector_output
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (first selectedPoint : AffinePoint curve.curve) (control work : Bool) (address : Address)
    (Reference : Register) (reference : Reference.Index) :
    Query.Sparse.predictedClearedNumericalVector physical curve first selectedPoint
        (Query.Sparse.Inputs.firstDivisionControls control work) address
        (Reference := Reference) reference =
      NormalizedVector.rootThreeFactorsAmplitude capacity • Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
          (Query.Sparse.Inputs.affineDifferenceXWord curve first selectedPoint)
          (Query.Sparse.Inputs.affineFirstDivisionWord params physical.within
            physical.inversionWithin physical.stream physical.width physical.widthBound
            curve first selectedPoint
            (Query.Sparse.Inputs.firstDivisionControls control work) address)
          (Query.Sparse.Inputs.firstDivisionControls control work) address)
        (Reference := Reference) reference := by
  have label := Query.Sparse.Inputs.first_division_difference_output_label physical curve
    sameModulus first selectedPoint control work address
  exact Query.Sparse.Inputs.scaled_sparse_call_vector_label_congr physical
    (NormalizedVector.rootThreeFactorsAmplitude capacity) (Reference := Reference) reference label

/-- The real original-good prefix supplies the exact next canonical words on every paid path. -/
lemma original_good_first_division_output_column (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx)
     (highRemaining lowWidth : Nat) (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
    (sameWidth : physical.width = Nat.add highRemaining lowWidth)
    (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (Nat.pow 2 (Nat.add (Nat.add highRemaining lowWidth) 1)))
    (feedback : Sampling.Storage.Frame ctx capacity capacity (Nat.pow 2 lowWidth))
    (curve : CurveSpec capacity) (sameModulus : Arithmetic.Sparse.modulus params =
      curve.field.modulus) (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
      curve table point original.1)
    {Branch : Type} (count : Nat) (selection : Branch → Fin count → Bool)
    (addend : Fin count → curve.curve.GroupPoint) (offset : curve.curve.GroupPoint)
    (branch : Branch)
    (good : ExceptionalOffsetAveraging.Admissible count selection addend offset branch)
    (step : Fin count) (goodActive : selection branch step = true)
    (first selectedPoint : AffinePoint curve.curve)
    (prefixValue : first.toGroupPoint =
      Mul.mul (α := curve.curve.GroupPoint) offset
        (ExceptionalOffsetAveraging.prefixMultiplier
          (G := curve.curve.GroupPoint) count selection addend branch step.val))
    (rowValue : selectedPoint.toGroupPoint = addend step)
    (control work : Bool) (address : Address)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) (reference : Reference.Index)
    (seed : Raw capacity) (outcome : Fin (Nat.pow 2 capacity)) :
    let source := Query.Sparse.Sequence.allocatedInputs physical.sameWires physical.stream
      bounded fits table feedback
    ∀ firstPath : source.Outcome (services := services) 0,
    ∀ secondPath : source.Outcome (services := services) 1,
    let initial : Raw capacity :=
      Query.Sparse.affineSeed physical curve first
        (Query.Sparse.Inputs.firstDivisionControls control work) address
    let lookup := selector capacity physical.stream (Nat.add highRemaining lowWidth) bounded
    let top := (selectorCoordinates lookup initial).1
    let row := (selectorCoordinates lookup initial).2
    selectedPoint.toMathlib =
      SMul.smul (M := Nat) (α := ClassicalAlgorithms.EllipticCurve.Point curve)
        (RuntimeTable.index top row).val point →
    Control.digitEnabled capacity physical.stream (Nat.add highRemaining lowWidth) bounded
      initial = true →
    HilbertOperator.applyVec
      (source.clearedDivisionOperator physical environment Reference original
        (firstPath, secondPath) seed outcome)
      (input_query_vector source Reference reference initial) =
      NormalizedVector.rootThreeFactorsAmplitude capacity • Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
          (Query.Sparse.Inputs.affineDifferenceXWord curve first selectedPoint)
          (Query.Sparse.Inputs.affineFirstDivisionWord params physical.within
            physical.inversionWithin physical.stream physical.width physical.widthBound
            curve first selectedPoint
            (Query.Sparse.Inputs.firstDivisionControls control work) address)
          (Query.Sparse.Inputs.firstDivisionControls control work) address)
        (Reference := Reference) reference := by
  intro source firstPath secondPath initial lookup top row represented active
  have actual := original_good_cleared_division_column (services := services) params physical
    highRemaining lowWidth bounded sameWidth fits table feedback curve sameModulus point original
    values count selection addend offset branch good step goodActive first selectedPoint prefixValue
    rowValue control work address environment Reference reference seed outcome firstPath secondPath
    represented active
  exact actual.trans (first_difference_predicted_vector_output physical curve sameModulus
    first selectedPoint control work address Reference reference)

/-- The actual independent affine quotient commutes with the original Reference encoding. -/
lemma first_affine_canonical_vector_output
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (first selectedPoint : AffinePoint curve.curve) (control work : Bool) (address : Address)
    (Reference : Register) (reference : Reference.Index) :
    let data := Query.Sparse.Inputs.affineFirstDivisionInput params physical.within
      physical.inversionWithin physical.stream physical.width physical.widthBound curve
      sameModulus first selectedPoint control work address
    NormalizedVector.rootThreeFactorsAmplitude capacity • Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
          (Query.Sparse.Inputs.affineDifferenceXWord curve first selectedPoint)
          (Query.Sparse.Inputs.affineFirstDivisionWord params physical.within
            physical.inversionWithin physical.stream physical.width physical.widthBound
            curve first selectedPoint
            (Query.Sparse.Inputs.firstDivisionControls control work) address)
          (Query.Sparse.Inputs.firstDivisionControls control work) address)
        (Reference := Reference) reference =
      NormalizedVector.rootThreeFactorsAmplitude capacity • Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
          data.input data.numerator
          (Query.Sparse.Inputs.firstDivisionControls data.control data.work) data.address)
        (Reference := Reference) reference := by
  intro data
  have label := Query.Sparse.Inputs.affineFirstDivisionInput_label params physical.within
    physical.inversionWithin physical.stream physical.width physical.widthBound curve
    sameModulus first selectedPoint control work address
  exact Query.Sparse.Inputs.scaled_sparse_call_vector_label_congr physical
    (NormalizedVector.rootThreeFactorsAmplitude capacity) (Reference := Reference) reference label


end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
