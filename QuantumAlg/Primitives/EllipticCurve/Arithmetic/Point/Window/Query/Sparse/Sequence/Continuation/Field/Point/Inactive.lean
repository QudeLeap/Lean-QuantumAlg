/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Steps
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Row
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Tail
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Point
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Inactive
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.Flags
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Seed

/-! # The disabled reference column through both paid divisions -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

namespace Query.Sparse.Inputs

private lemma compose_disabled_point_fields {modulus : Nat}
    {input numerator afterX afterY column2 column3 column4 column5 : ZMod modulus}
    {selected current normal : Bool} {output : ZMod modulus × ZMod modulus}
    (tail : output = pointTailFieldPair modulus afterX afterY column3 column4 column5
      current normal)
    (square : afterX = thirdFieldX modulus input numerator column2 selected)
    (product : afterY = selectedFieldProduct modulus selected afterX numerator)
    (digit : current = selected) (inactive : selected = false) :
    output = (input, numerator) := by
  subst selected
  subst current
  have x : afterX = input := by
    simpa only [thirdFieldX, Bool.false_eq_true, ↓reduceIte] using square
  have y : afterY = numerator := by
    simpa only [selectedFieldProduct, MeasuredPointAddition.normalControl,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte] using product
  have finished : output = (afterX, afterY) := by
    simpa only [pointTailFieldPair, fourthFieldPair, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] using tail
  exact finished.trans (Prod.ext x y)

private lemma disabled_third_complete_tail_fields
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {History : Type}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    (sameStream : physical.stream = source.stream)
    (sameWidth : physical.width = Nat.add source.highRemaining source.lowWidth)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (data : CanonicalInput params capacity)
    (third : source.Outcome (services := services) 2)
    (path : Call.ResetOutcome (services := services) physical.frame)
    (exceptional : source.Outcome (services := services) 3)
    (fourth : source.Outcome (services := services) 4)
    (storage3 : RuntimeTable.CycleStorage (source.parameters 3) original.1
      (Arithmetic.Sparse.modulus params))
    (inactive : Control.digitEnabled capacity source.stream
      (Nat.add source.highRemaining source.lowWidth) source.bounded
      (pointInputRaw physical.inversionWithin data data.input data.numerator) = false) :
    let output := thirdCompleteTailOutput (services := services) physical source original
      third path exceptional fourth data storage3
    fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity output.input output.numerator =
      fieldWordCoordinates (Arithmetic.Sparse.modulus params) capacity
        data.input data.numerator := by
  intro output
  let returned := thirdCompleteReturned (services := services) physical source original third path
  have storage := third_complete_returned_cycle_storage (services := services)
    physical source original third path 3 storage3
  have actual := point_tail_output_field (services := services) physical source returned.1
    exceptional fourth (thirdMultiplicationOutput physical source original.1 data) storage
    sameStream sameWidth
  have digit := multiplication_output_selected_digit_eq physical source original.1 data
  have square := third_multiplication_x_field physical source original.1 data sameStream sameWidth
  have product := third_multiplication_y_field physical source original.1 data sameStream sameWidth
  exact compose_disabled_point_fields actual square product digit inactive

private lemma disabled_first_returned_tail_blank
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {History : Type}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    (sameStream : physical.stream = source.stream)
    (sameWidth : physical.width = Nat.add source.highRemaining source.lowWidth)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (paths : source.Outcome (services := services) 0 × source.Outcome (services := services) 1)
    (firstSeed : Raw capacity) (firstOutcome : Fin (Nat.pow 2 capacity))
    (third : source.Outcome (services := services) 2)
    (secondSeed : Raw capacity) (secondOutcome : Fin (Nat.pow 2 capacity))
    (exceptional : source.Outcome (services := services) 3)
    (fourth : source.Outcome (services := services) 4) (data : CanonicalInput params capacity)
    (storage3 : RuntimeTable.CycleStorage (source.parameters 3) original.1
      (Arithmetic.Sparse.modulus params))
    (inactive : Control.digitEnabled capacity source.stream
      (Nat.add source.highRemaining source.lowWidth) source.bounded
      (pointInputRaw physical.inversionWithin data data.input data.numerator) = false) :
    let output := firstReturnedTailOutput (services := services) physical source original paths
      firstSeed firstOutcome third secondSeed secondOutcome exceptional fourth data storage3
    Seed.blank output.input output.numerator output.flags (output.address, 0) =
      Seed.blank data.input data.numerator (firstDivisionControls data.control data.work)
        (data.address, 0) := by
  intro output
  let returned := source.clearedDivisionRecord physical original paths firstSeed firstOutcome
  let path := Call.Sparse.Multiplication.multiplicationOutcomePath
    (services := services) physical secondSeed secondOutcome
  have storage := first_cleared_division_cycle_storage (services := services)
    physical source original paths firstSeed firstOutcome 3 storage3
  have fields := disabled_third_complete_tail_fields (services := services)
    physical source sameStream sameWidth returned data third path exceptional fourth
    storage inactive
  have x := finite_word_eq_of_field output.inputBound data.inputBound (pair_first_eq fields)
  have y := finite_word_eq_of_field output.numeratorBound data.numeratorBound
    (pair_second_eq fields)
  have metadata := first_returned_tail_flags_address (services := services) physical source
    original paths firstSeed firstOutcome third secondSeed secondOutcome exceptional fourth data
    storage3
  exact finite_blank_congr x y metadata.1 metadata.2

end Query.Sparse.Inputs

end
open Query.Sparse.Inputs
section InactivePoint

variable (params : Arithmetic.Sparse.Parameters)
      {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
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
        curve table point original.1) (data : Query.Sparse.CanonicalInput params capacity)
  (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
    services).Environment) (Reference : Register)
      (reference : Reference.Index) (seed : Raw capacity) (outcome : Fin (Nat.pow 2 capacity))

include sameModulus sameWidth values in
private lemma allocated_inactive_first_column :
    let source := Query.Sparse.Sequence.allocatedInputs physical.sameWires physical.stream
      bounded fits table feedback
    ∀ firstPath : source.Outcome (services := services) 0,
    ∀ secondPath : source.Outcome (services := services) 1,
    let initial := Query.Sparse.Seed.seeded physical data.input data.numerator
      (firstDivisionControls data.control data.work) (data.address, 0)
    Control.digitEnabled capacity physical.stream (Nat.add highRemaining lowWidth)
      bounded initial = false →
    HilbertOperator.applyVec
      (source.clearedDivisionOperator physical environment Reference original
        (queryPairOutcome firstPath secondPath) seed outcome)
      (input_query_vector source Reference reference initial) =
      NormalizedVector.rootThreeFactorsAmplitude capacity • Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
          data.input data.numerator (firstDivisionControls data.control data.work) data.address)
        (Reference := Reference) reference := by
  intro source firstPath secondPath initial inactive
  have firstColumn := original_inactive_first_division_output_column (services := services)
    params physical highRemaining lowWidth bounded sameWidth fits table feedback curve sameModulus
    point original values data.input data.numerator data.control data.work data.address
    data.inputBound data.numeratorBound environment Reference reference seed outcome
    firstPath secondPath inactive
  have label := disabled_first_prefix_label physical (Nat.add highRemaining lowWidth)
    bounded sameWidth data inactive
  have transport := scaled_sparse_call_vector_label_congr physical
    (NormalizedVector.rootThreeFactorsAmplitude capacity) (Reference := Reference) reference label
  exact firstColumn.trans transport

include sameModulus sameWidth values in
/-- Every original disabled canonical input retains its full words through the same Point paths. -/
lemma original_inactive_complete_point_column :
    let source := Query.Sparse.Sequence.allocatedInputs physical.sameWires physical.stream
      bounded fits table feedback
    ∀ firstPath : source.Outcome (services := services) 0,
    ∀ secondPath : source.Outcome (services := services) 1,
    ∀ third : source.Outcome (services := services) 2,
    ∀ secondSeed : Raw capacity, ∀ secondOutcome : Fin (Nat.pow 2 capacity),
    ∀ exceptional : source.Outcome (services := services) 3,
    ∀ fourth : source.Outcome (services := services) 4,
    ∀ fifth : source.Outcome (services := services) 5,
    let initial := Query.Sparse.Seed.seeded physical data.input data.numerator
      (firstDivisionControls data.control data.work) (data.address, 0)
    Control.digitEnabled capacity physical.stream (Nat.add highRemaining lowWidth)
      bounded initial = false →
    HilbertOperator.applyVec
      (firstCompletePointWordOperator (services := services) physical source environment Reference
        original (queryPairOutcome firstPath secondPath) seed outcome third secondSeed secondOutcome
        exceptional fourth fifth)
      (input_query_vector source Reference reference initial) =
      originalPointWordAmplitude capacity • Call.Sparse.Division.vector physical
        (Query.Sparse.Seed.blank data.input data.numerator
          (firstDivisionControls data.control data.work) (data.address, 0))
        (Reference := Reference) reference := by
  intro source firstPath secondPath third secondSeed secondOutcome exceptional fourth fifth
    initial inactive
  have firstActual := allocated_inactive_first_column (services := services)
    params physical highRemaining lowWidth bounded sameWidth fits table feedback curve sameModulus
    point original values data environment Reference reference seed outcome
    firstPath secondPath inactive
  have tail := allocated_first_returned_point_tail_column (services := services)
    params physical highRemaining lowWidth bounded fits table feedback curve sameModulus point
    original values environment Reference reference seed outcome data
    firstPath secondPath third secondSeed secondOutcome exceptional fourth fifth
  have actual := HilbertOperator.applyVec_two firstActual tail
  have storage3 := allocated_query_storage params physical.sameWires physical.stream
    highRemaining lowWidth bounded fits table feedback curve sameModulus point original.1 values 3
  have blank := disabled_first_returned_tail_blank (services := services) physical source
    rfl sameWidth original (queryPairOutcome firstPath secondPath) seed outcome third secondSeed
    secondOutcome exceptional fourth data storage3 inactive
  exact actual.trans (scaled_sparse_call_vector_label_congr physical
    (originalPointWordAmplitude capacity) (Reference := Reference) reference blank)

end InactivePoint

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
