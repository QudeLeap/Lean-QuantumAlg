/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Canonical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Tail
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Storage
import all QuantumAlg.Core.Base.Gate.Columns

/-!
# The original good input feeds every actual Sparse numerical point child

The original admissibility and represented affine row supply the same two
coordinate differences and canonical quotient internally. Their genuine
first returned record feeds the third query and complete second Call, then
the original exceptional/native/final-query/reverse-seed tail. Every paid
outcome and the complete Reference remain explicit. The field identity and
the separate original forward-seed/digit-H entry remain later obligations.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

namespace Query.Sparse.Inputs

/-- The original three first-prefix and five remaining paid full-capacity amplitudes. -/
def originalPointWordAmplitude (capacity : Nat) : ℂ :=
  NormalizedVector.rootThreeFactorsAmplitude capacity * thirdCompleteTailAmplitude capacity

end Query.Sparse.Inputs

section OriginalGoodCompletePointWordColumn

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
  (seed : Raw capacity) (outcome : Fin (Nat.pow 2 capacity))

include sameWidth values good goodActive prefixValue rowValue in
private lemma original_good_first_canonical_column :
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
    let firstData := Query.Sparse.Inputs.affineFirstDivisionInput params physical.within
      physical.inversionWithin physical.stream physical.width physical.widthBound curve
      sameModulus first selectedPoint control work address
    HilbertOperator.applyVec
      (source.clearedDivisionOperator physical environment Reference original
        (firstPath, secondPath) seed outcome)
      (input_query_vector source Reference reference initial) =
      NormalizedVector.rootThreeFactorsAmplitude capacity • Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
          firstData.input firstData.numerator
          (Query.Sparse.Inputs.firstDivisionControls firstData.control firstData.work)
          firstData.address)
        (Reference := Reference) reference := by
  intro source firstPath secondPath initial lookup top row represented active firstData
  have firstColumn := original_good_first_division_output_column (services := services)
    params physical highRemaining lowWidth bounded sameWidth fits table feedback curve sameModulus
    point original values count selection addend offset branch good step goodActive first
    selectedPoint prefixValue rowValue control work address environment Reference reference
    seed outcome firstPath secondPath represented active
  have transported := first_affine_canonical_vector_output physical curve sameModulus
    first selectedPoint control work address Reference reference
  exact firstColumn.trans transported

private lemma allocated_first_returned_point_tail_column
    (firstData : Query.Sparse.CanonicalInput params capacity) :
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
    let storage3 := allocated_query_storage params physical.sameWires physical.stream
      highRemaining lowWidth bounded fits table feedback curve sameModulus point
        original.1 values 3
    let output := Query.Sparse.Inputs.firstReturnedTailOutput (services := services)
      physical source original (Query.Sparse.Inputs.queryPairOutcome firstPath secondPath)
        seed outcome third secondSeed secondOutcome
      exceptional fourth firstData storage3
    HilbertOperator.applyVec
      (Query.Sparse.Inputs.firstReturnedTailOperator (services := services)
        physical source environment Reference original
        (Query.Sparse.Inputs.queryPairOutcome firstPath secondPath) seed outcome
        third secondSeed secondOutcome exceptional fourth fifth)
      (Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
          firstData.input firstData.numerator
          (Query.Sparse.Inputs.firstDivisionControls firstData.control firstData.work)
          firstData.address)
        (Reference := Reference) reference) =
      Query.Sparse.Inputs.thirdCompleteTailAmplitude capacity •
        Call.Sparse.Division.vector physical
          (Query.Sparse.Seed.blank output.input output.numerator output.flags (output.address, 0))
          (Reference := Reference) reference := by
  intro source firstPath secondPath third secondSeed secondOutcome exceptional fourth fifth
    storage3 output
  let storageAt := allocated_query_storage params physical.sameWires physical.stream
    highRemaining lowWidth bounded fits table feedback curve sameModulus point original.1 values
  have storage2 := storageAt 2
  have storage4 := storageAt 4
  have storage5 := storageAt 5
  have prime := Query.Sparse.Inputs.first_modulus_prime_of_curve
    (Arithmetic.Sparse.modulus params) curve sameModulus
  exact Query.Sparse.Inputs.input_first_returned_tail_output_column
    (services := services) (History := History) physical source prime original
    (Query.Sparse.Inputs.queryPairOutcome firstPath secondPath) seed outcome
    environment Reference reference firstData
    third secondSeed secondOutcome exceptional fourth fifth storage2 storage3 storage4 storage5

include sameWidth good goodActive prefixValue rowValue in
/-- The complete original good domain supplies the actual remaining children internally. -/
lemma original_good_complete_point_word_column :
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
    let firstData := Query.Sparse.Inputs.affineFirstDivisionInput params physical.within
      physical.inversionWithin physical.stream physical.width physical.widthBound curve
      sameModulus first selectedPoint control work address
    let storage3 := allocated_query_storage params physical.sameWires physical.stream
      highRemaining lowWidth bounded fits table feedback curve sameModulus point
        original.1 values 3
    let output := Query.Sparse.Inputs.firstReturnedTailOutput (services := services)
      physical source original (Query.Sparse.Inputs.queryPairOutcome firstPath secondPath)
        seed outcome third secondSeed secondOutcome
      exceptional fourth firstData storage3
    HilbertOperator.applyVec
      (Query.Sparse.Inputs.firstCompletePointWordOperator (services := services)
          physical source environment Reference original
          (Query.Sparse.Inputs.queryPairOutcome firstPath secondPath) seed outcome
          third secondSeed secondOutcome exceptional fourth fifth)
      (input_query_vector source Reference reference initial) =
      Query.Sparse.Inputs.originalPointWordAmplitude capacity •
        Call.Sparse.Division.vector physical
          (Query.Sparse.Seed.blank output.input output.numerator output.flags (output.address, 0))
          (Reference := Reference) reference := by
  intro source firstPath secondPath third secondSeed secondOutcome exceptional fourth fifth
    initial lookup top row represented active firstData storage3 output
  have firstActual := original_good_first_canonical_column (services := services)
    params physical highRemaining lowWidth bounded sameWidth fits table feedback curve sameModulus
    point original values count selection addend offset branch good step goodActive first
    selectedPoint prefixValue rowValue control work address environment Reference reference
    seed outcome firstPath secondPath represented active
  have last := allocated_first_returned_point_tail_column (services := services)
    params physical highRemaining lowWidth bounded fits table feedback curve sameModulus point
    original values environment Reference reference seed outcome firstData
    firstPath secondPath third secondSeed secondOutcome exceptional fourth fifth
  exact HilbertOperator.applyVec_two firstActual last

end OriginalGoodCompletePointWordColumn

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
