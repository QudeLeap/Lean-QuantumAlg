/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Steps
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Point
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Table
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Affine
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Affine.Values
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Initial
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.Flags
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Seed

/-! # The active reference column through both paid divisions -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

namespace Query.Sparse.Inputs

section ReturnedCoordinates

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {History : Type}
  (physical : Call.Sparse.Parameters params capacity ctx)
  (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
  (sameWidth : physical.width = Nat.add highRemaining lowWidth)
  (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
  (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
    (Nat.pow 2 (Nat.add (Nat.add highRemaining lowWidth) 1)))
  (feedback : Sampling.Storage.Frame ctx capacity capacity (Nat.pow 2 lowWidth))
  (curve : CurveSpec capacity) (sameModulus : Arithmetic.Sparse.modulus params =
    curve.field.modulus) (point : ClassicalAlgorithms.EllipticCurve.Point curve)
  (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
  (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
    curve table point original.1) (data : CanonicalInput params capacity)
  (selected : AffinePoint curve.curve)
  (firstX firstY : Fin (Nat.pow 2 capacity))

private def ReturnedPointFieldSteps : Prop :=
    let source := Query.Sparse.Sequence.allocatedInputs physical.sameWires physical.stream
      bounded fits table feedback
    let initial := pointInputRaw physical.inversionWithin data firstX firstY
    ∀ third : source.Outcome (services := services) 2,
    ∀ path : Call.ResetOutcome (services := services) physical.frame,
    ∀ exceptional : source.Outcome (services := services) 3,
    ∀ fourth : source.Outcome (services := services) 4,
    selected.toMathlib = fieldSelectedRowIndex capacity physical.stream
      (Nat.add highRemaining lowWidth) bounded initial • point →
    let storage3 := allocated_query_storage params physical.sameWires physical.stream
      highRemaining lowWidth bounded fits table feedback curve sameModulus point
      original.1 values 3
    let output := thirdCompleteTailOutput (services := services) physical source original
      third path exceptional fourth data storage3
    let movedCurve := MeasuredPointAddition.curveAtModulus curve sameModulus.symm
    let movedSelected := MeasuredPointAddition.affineAtModulus curve sameModulus.symm selected
    fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity output.input output.numerator =
      pointInputFieldSteps movedCurve movedSelected physical.inversionWithin physical.stream
        (Nat.add highRemaining lowWidth) bounded data firstX firstY

include sameWidth in
private lemma returned_point_field_steps :
    ReturnedPointFieldSteps physical bounded fits table feedback curve sameModulus point
      original values data selected firstX firstY := by
  unfold ReturnedPointFieldSteps
  intro source initial third path exceptional fourth represented storage3 output
    movedCurve movedSelected
  let current := pointInputRaw physical.inversionWithin data data.input data.numerator
  have representedData := point_input_row_representation curve point selected
    physical.inversionWithin physical.stream (Nat.add highRemaining lowWidth) bounded
    data firstX firstY represented
  have tail := allocated_third_complete_tail_field (services := services) physical bounded
    sameWidth fits table feedback curve sameModulus point original values data selected
    third path exceptional fourth representedData
  have square := third_multiplication_x_field physical source original.1 data rfl sameWidth
  have column := allocated_selected_affine_column_field physical.sameWires physical.stream bounded
    fits table feedback curve (Arithmetic.Sparse.modulus params) sameModulus.symm point original.1
    values selected 2 current representedData
  have digit := point_input_digit_same physical.inversionWithin physical.stream
    (Nat.add highRemaining lowWidth) bounded data firstX firstY
  exact point_input_steps_of_actual_fields movedCurve movedSelected physical.inversionWithin
    physical.stream (Nat.add highRemaining lowWidth) bounded data firstX firstY
    tail square column digit

end ReturnedCoordinates

section

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {History : Type}
  (physical : Call.Sparse.Parameters params capacity ctx)
  (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
    (sameWidth : physical.width = Nat.add highRemaining lowWidth)
    (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
  (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
    (Nat.pow 2 (Nat.add (Nat.add highRemaining lowWidth) 1)))
    (feedback : Sampling.Storage.Frame ctx capacity capacity (Nat.pow 2 lowWidth))
  (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (point : ClassicalAlgorithms.EllipticCurve.Point curve)
  (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
  (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
    curve table point original.1)
  (first selected : AffinePoint curve.curve)
    (domain : GenericAddDomain first selected) (control work : Bool) (address : Address)

include sameWidth domain in
private lemma returned_affine_fields :
    let source := Query.Sparse.Sequence.allocatedInputs physical.sameWires physical.stream
      bounded fits table feedback
    let initial := Query.Sparse.affineSeed physical curve first
      (firstDivisionControls control work) address
    ∀ third : source.Outcome (services := services) 2,
    ∀ path : Call.ResetOutcome (services := services) physical.frame,
    ∀ exceptional : source.Outcome (services := services) 3,
    ∀ fourth : source.Outcome (services := services) 4,
    selected.toMathlib = fieldRowPoint curve point
      (fieldSelectedRowIndex capacity physical.stream
        (Nat.add highRemaining lowWidth) bounded initial) →
    Control.digitEnabled capacity physical.stream (Nat.add highRemaining lowWidth)
      bounded initial = true →
    let data := affineFirstDivisionInput params physical.within physical.inversionWithin
      physical.stream physical.width physical.widthBound curve sameModulus
      first selected control work address
    let storage3 := allocated_query_storage params physical.sameWires physical.stream
      highRemaining lowWidth bounded fits table feedback curve sameModulus point
      original.1 values 3
    let output := thirdCompleteTailOutput (services := services) physical source original third
      path exceptional fourth data storage3
    fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity output.input output.numerator =
      fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity
        (pointAdditionWords curve first selected).1
        (pointAdditionWords curve first selected).2 := by
  intro source initial third path exceptional fourth represented active data storage3 output
  have steps := returned_point_field_steps (services := services) physical bounded sameWidth
    fits table feedback curve sameModulus point original values data selected
    (coordinateWord curve first.x) (coordinateWord curve first.y)
    third path exceptional fourth represented
  have mathematical := affine_first_field_steps params physical.within physical.inversionWithin
    physical.stream physical.width physical.widthBound (Nat.add highRemaining lowWidth) bounded
    sameWidth curve sameModulus first selected domain control work address active
  exact steps.trans mathematical

private def FullPointFields : Prop :=
    let source := Query.Sparse.Sequence.allocatedInputs physical.sameWires physical.stream
      bounded fits table feedback
    let initial := Query.Sparse.affineSeed physical curve first
      (firstDivisionControls control work) address
    ∀ paths : source.Outcome (services := services) 0 × source.Outcome (services := services) 1,
    ∀ firstSeed : Raw capacity, ∀ firstOutcome : Fin (Nat.pow 2 capacity),
    ∀ third : source.Outcome (services := services) 2,
    ∀ secondSeed : Raw capacity, ∀ secondOutcome : Fin (Nat.pow 2 capacity),
    ∀ exceptional : source.Outcome (services := services) 3,
    ∀ fourth : source.Outcome (services := services) 4,
    selected.toMathlib = fieldRowPoint curve point
      (fieldSelectedRowIndex capacity physical.stream
        (Nat.add highRemaining lowWidth) bounded initial) →
    Control.digitEnabled capacity physical.stream (Nat.add highRemaining lowWidth)
      bounded initial = true →
    let data := affineFirstDivisionInput params physical.within physical.inversionWithin
      physical.stream physical.width physical.widthBound curve sameModulus
      first selected control work address
    let storage3 := allocated_query_storage params physical.sameWires physical.stream
      highRemaining lowWidth bounded fits table feedback curve sameModulus point
      original.1 values 3
    let output := firstReturnedTailOutput (services := services) physical source original paths
      firstSeed firstOutcome third secondSeed secondOutcome exceptional fourth data storage3
    fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity output.input output.numerator =
      fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity
        (pointAdditionWords curve first selected).1
        (pointAdditionWords curve first selected).2

include sameWidth domain in
private lemma full_point_output_fields :
    FullPointFields physical bounded fits table feedback curve sameModulus point
      original values first selected control work address := by
  unfold FullPointFields
  intro source initial paths firstSeed firstOutcome third secondSeed secondOutcome exceptional
    fourth represented active data storage3 output
  let returned := source.clearedDivisionRecord physical original paths firstSeed firstOutcome
  let path := Call.Sparse.Multiplication.multiplicationOutcomePath
    (services := services) physical secondSeed secondOutcome
  have retained := allocated_first_cleared_division_table_value (services := services)
    physical bounded fits table feedback curve point original values paths firstSeed firstOutcome
  exact returned_affine_fields (services := services)
    (History := History × (source.clearedDivisionCode physical (services := services)).Path)
    physical bounded sameWidth fits table feedback curve sameModulus point returned retained
    first selected domain control work address third path exceptional fourth represented active

end

end Query.Sparse.Inputs

/-- The original complete good branch has the independent affine-addition full Reference column. -/
lemma original_good_complete_point_field_column (params : Arithmetic.Sparse.Parameters)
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
    ∀ third : source.Outcome (services := services) 2,
    ∀ secondSeed : Raw capacity,
    ∀ secondOutcome : Fin (Nat.pow 2 capacity),
    ∀ exceptional : source.Outcome (services := services) 3,
    ∀ fourth : source.Outcome (services := services) 4,
    ∀ fifth : source.Outcome (services := services) 5,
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
    let target := Query.Sparse.Inputs.pointAdditionWords curve first selectedPoint
    HilbertOperator.applyVec
      (Query.Sparse.Inputs.firstCompletePointWordOperator (services := services)
          physical source environment Reference original
          (Query.Sparse.Inputs.queryPairOutcome firstPath secondPath) seed outcome
          third secondSeed secondOutcome exceptional fourth fifth)
      (input_query_vector source Reference reference initial) =
      Query.Sparse.Inputs.originalPointWordAmplitude capacity •
        Call.Sparse.Division.vector physical
          (Query.Sparse.Seed.blank target.1 target.2
            (Query.Sparse.Inputs.firstDivisionControls control work) (address, 0))
          (Reference := Reference) reference := by
  intro source firstPath secondPath third secondSeed secondOutcome exceptional fourth fifth
    initial lookup top row represented active target
  let data := Query.Sparse.Inputs.affineFirstDivisionInput params physical.within
    physical.inversionWithin physical.stream physical.width physical.widthBound curve
    sameModulus first selectedPoint control work address
  let storage3 := allocated_query_storage params physical.sameWires physical.stream
    highRemaining lowWidth bounded fits table feedback curve sameModulus point
    original.1 values 3
  let output := Query.Sparse.Inputs.firstReturnedTailOutput (services := services)
    physical source original (Query.Sparse.Inputs.queryPairOutcome firstPath secondPath)
      seed outcome third secondSeed secondOutcome exceptional fourth data storage3
  have column := original_good_complete_point_word_column (services := services)
    params physical highRemaining lowWidth bounded sameWidth fits table feedback curve sameModulus
    point original values count selection addend offset branch good step goodActive first
    selectedPoint prefixValue rowValue control work address environment Reference reference
    seed outcome firstPath secondPath third secondSeed secondOutcome exceptional fourth fifth
    represented active
  have domain := original_good_coordinate_domain curve count selection addend offset branch
    good step goodActive first selectedPoint prefixValue rowValue
  have generic := Query.Sparse.Inputs.affine_domain_of_positive curve.curve
    first selectedPoint domain.1
  have fields := Query.Sparse.Inputs.full_point_output_fields (services := services)
    physical bounded sameWidth fits table feedback curve sameModulus point original values
    first selectedPoint generic control work address
    (Query.Sparse.Inputs.queryPairOutcome firstPath secondPath) seed outcome third secondSeed
    secondOutcome exceptional fourth represented active
  have cleanup := Query.Sparse.Inputs.first_returned_tail_flags_address (services := services)
    physical source original (Query.Sparse.Inputs.queryPairOutcome firstPath secondPath)
    seed outcome third secondSeed secondOutcome exceptional fourth data storage3
  have label := Query.Sparse.Inputs.blank_eq_of_point_fields params curve sameModulus
    first selectedPoint output control work address fields cleanup.1 cleanup.2
  have transported := Query.Sparse.Inputs.scaled_sparse_call_vector_label_congr physical
    (Query.Sparse.Inputs.originalPointWordAmplitude capacity) (Reference := Reference)
    reference label
  exact column.trans transported

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
