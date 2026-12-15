/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Coordinates.Bounds
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Pair.Vector
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Pair.Target
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Storage
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.First
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Second
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Setter
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Seed

/-! # Composition of the two measured coordinate queries on the original point table -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

/-- The existing actual X-difference word is within the same original modulus. -/
private lemma first_difference_word_bound (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (first selectedPoint : AffinePoint curve.curve) :
    (firstDifferenceWord curve first selectedPoint).val < Arithmetic.Sparse.modulus params := by
  exact Query.Sparse.Coordinates.coordinate_bound params curve sameModulus
    (first.x - selectedPoint.x)

/-- Both real selector observations survive the original intermediate seed update. -/
private lemma pair_seed_selector_invariants (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (curve : CurveSpec capacity) (first selectedPoint : AffinePoint curve.curve)
    (flags : Frame.Controls) (address : Address) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      (coordinateWord curve first.x) (coordinateWord curve first.y) flags address
    let intermediate := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      (firstDifferenceWord curve first selectedPoint) (coordinateWord curve first.y) flags address
    let lookup := selector capacity stream (highRemaining + lowWidth) bounded
    Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial =
        Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded intermediate ∧
      selectorCoordinates lookup initial = selectorCoordinates lookup intermediate := by
  intro initial intermediate lookup
  exact ⟨actual_seeded_digit_same (Arithmetic.Sparse.modulus params) capacity seedWithin
    (coordinateWord curve first.x) (coordinateWord curve first.y)
    (firstDifferenceWord curve first selectedPoint) (coordinateWord curve first.y)
    flags address stream (highRemaining + lowWidth) bounded,
    actual_seeded_selector_coordinates_same (Arithmetic.Sparse.modulus params) capacity seedWithin
      (coordinateWord curve first.x) (coordinateWord curve first.y)
      (firstDifferenceWord curve first selectedPoint) (coordinateWord curve first.y)
      flags address stream highRemaining lowWidth bounded⟩

/-- The exact point representation and true digit transport to the real intermediate seed. -/
private lemma pair_seed_active_conditions (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (curve : CurveSpec capacity) (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    (first selectedPoint : AffinePoint curve.curve) (flags : Frame.Controls) (address : Address)
    (stream : Fin 2) (highRemaining lowWidth : Nat)
    (bounded : highRemaining + lowWidth ≤ 15) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      (coordinateWord curve first.x) (coordinateWord curve first.y) flags address
    let intermediate := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      (firstDifferenceWord curve first selectedPoint) (coordinateWord curve first.y) flags address
    let lookup := selector capacity stream (highRemaining + lowWidth) bounded
    selectedPoint.toMathlib = (RuntimeTable.index
      (selectorCoordinates lookup initial).1 (selectorCoordinates lookup initial).2).val • point →
    Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial = true →
    selectedPoint.toMathlib = (RuntimeTable.index
        (selectorCoordinates lookup intermediate).1
        (selectorCoordinates lookup intermediate).2).val • point ∧
      Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded intermediate =
        true := by
  intro initial intermediate lookup represented active
  have observations := pair_seed_selector_invariants params seedWithin curve first selectedPoint
    flags address stream highRemaining lowWidth bounded
  exact ⟨represented.trans (congrArg
    (fun value : Bool × Fin (2 ^ (highRemaining + lowWidth)) =>
      (RuntimeTable.index (width := highRemaining + lowWidth) value.1 value.2).val • point)
    observations.2), observations.1.symm.trans active⟩

/-- Both actual inactive paid queries preserve the full seed and arbitrary Reference. -/
private lemma input_inactive_pair_vector_column (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Query.Sparse.Inputs capacity ctx)
    (store : Store ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) (reference : Reference.Index)
    (firstPath : source.Outcome (services := services) 0)
    (secondPath : source.Outcome (services := services) 1)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (storage0 : RuntimeTable.CycleStorage (source.parameters 0) store
      (Arithmetic.Sparse.modulus params))
    (storage1 : RuntimeTable.CycleStorage (source.parameters 1)
      (source.record params within 0 store firstPath).1 (Arithmetic.Sparse.modulus params)) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      input numerator flags address
    Control.digitEnabled capacity source.stream (source.highRemaining + source.lowWidth)
      source.bounded initial = false →
    HilbertOperator.applyVec
      (queryPairOperator params within source environment Reference store (firstPath, secondPath))
      (input_query_vector source Reference reference initial) =
      input_pair_scaled_vector source Reference reference initial := by
  intro initial inactive
  have firstRaw := original_seeded_inactive_body_target params within source.stream
    source.highRemaining source.lowWidth source.bounded source.fits
    (RuntimeTable.storedWordTable (source.parameters 0) store) seedWithin input numerator
    flags address 0 (by decide) inactive
  have secondRaw := original_seeded_inactive_body_target params within source.stream
    source.highRemaining source.lowWidth source.bounded source.fits
    (RuntimeTable.storedWordTable (source.parameters 1)
      (source.record params within 0 store firstPath).1)
    seedWithin input numerator flags address 1 (by decide) inactive
  exact input_pair_target_column params within source store environment Reference reference
    (firstPath, secondPath) seedWithin input numerator input numerator flags address
    inputBound numeratorBound
    inputBound numeratorBound storage0 storage1 firstRaw initial secondRaw

private lemma pair_operand_bounds (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (curve : CurveSpec capacity) (sameModulus : Arithmetic.Sparse.modulus params =
      curve.field.modulus) (first selectedPoint : AffinePoint curve.curve) :
    ((coordinateWord curve first.x).val < Arithmetic.Sparse.modulus params ∧
      (coordinateWord curve first.y).val < Arithmetic.Sparse.modulus params) ∧
      (firstDifferenceWord curve first selectedPoint).val < Arithmetic.Sparse.modulus params :=
  ⟨Query.Sparse.Coordinates.affine_bounds params curve sameModulus first,
    first_difference_word_bound params curve sameModulus first selectedPoint⟩

/-- The two actual query outcomes act on the same allocated source and retained reference. -/
private def OriginalPairColumnAt (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Query.Sparse.Inputs capacity ctx)
    (store : Store ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) (reference : Reference.Index)
    (firstPath : source.Outcome (services := services) 0)
    (secondPath : source.Outcome (services := services) 1)
    (initial target : Raw capacity) : Prop :=
  let paths : source.Outcome (services := services) 0 × source.Outcome (services := services) 1 :=
    ⟨firstPath, secondPath⟩
  HilbertOperator.applyVec
    (@queryPairOperator params capacity ctx services within source environment
      Reference store paths)
    (@input_query_vector capacity ctx source Reference reference initial) =
    @input_pair_scaled_vector capacity ctx source Reference reference target

section

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (stream : Fin 2) (highRemaining lowWidth : Nat)
  (bounded : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ capacity)
  (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
    (2 ^ (highRemaining + lowWidth + 1)))
  (feedback : Sampling.Storage.Frame ctx capacity capacity (2 ^ lowWidth))
  (curve : CurveSpec capacity)
  (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
  (point : ClassicalAlgorithms.EllipticCurve.Point curve) (store : Store ctx)
  (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
    curve table point store)

include sameModulus

include point values in
/-- The first outcome preserves the stored point table and certifies the two actual reads. -/
private lemma actual_pair_storage_from_first_record :
    let source := Query.Sparse.Sequence.allocatedInputs same stream bounded fits table feedback
    ∀ firstPath : source.Outcome (services := services) 0,
      ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue curve table point
        (source.record params within 0 store firstPath).1 ∧
      RuntimeTable.CycleStorage (source.parameters 0) store (Arithmetic.Sparse.modulus params) ∧
      RuntimeTable.CycleStorage (source.parameters 1)
        (source.record params within 0 store firstPath).1 (Arithmetic.Sparse.modulus params) := by
  intro source firstPath
  have retained := @Query.Sparse.Sequence.allocatedInputs_record_tableValue services params
    capacity highRemaining lowWidth ctx within same stream bounded fits table feedback curve point
    store values firstPath
  have first := allocated_query_storage params same stream highRemaining lowWidth bounded
    fits table feedback curve sameModulus point store values 0
  have second := allocated_query_storage params same stream highRemaining lowWidth bounded
    fits table feedback curve sameModulus point (source.record params within 0 store firstPath).1
    retained 1
  exact ⟨retained, first, second⟩

variable (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)

section

variable (first selectedPoint : AffinePoint curve.curve) (flags : Frame.Controls)
  (address : Address)
  (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
    services).Environment) (Reference : Register) (reference : Reference.Index)

/-- The vertical read uses the digit and row of the original seed on the returned store. -/
private lemma active_second_result_from_first_record :
    let source := Query.Sparse.Sequence.allocatedInputs same stream bounded fits table feedback
    ∀ firstPath : source.Outcome (services := services) 0,
    let returned := (source.record params within 0 store firstPath).1
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      (coordinateWord curve first.x) (coordinateWord curve first.y) flags address
    let intermediate := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      (firstDifferenceWord curve first selectedPoint) (coordinateWord curve first.y) flags address
    let lookup := selector capacity stream (highRemaining + lowWidth) bounded
    let top := (selectorCoordinates lookup initial).1
    let row := (selectorCoordinates lookup initial).2
    selectedPoint.toMathlib = (RuntimeTable.index top row).val • point →
    Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial = true →
    ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue curve table point
      returned →
    (queryStages params within stream highRemaining lowWidth bounded fits
      (RuntimeTable.storedWordTable (source.parameters 1) returned) 1 intermediate).2.2 =
    seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      (firstDifferenceWord curve first selectedPoint)
      (secondDifferenceWord curve first selectedPoint) flags address := by
  intro source firstPath returned initial intermediate lookup top row represented active retained
  have bound := first_difference_word_bound params curve sameModulus first selectedPoint
  have conditions := pair_seed_active_conditions params seedWithin curve point first
    selectedPoint flags address stream highRemaining lowWidth bounded represented active
  exact @original_second_result_raw params capacity ctx within same stream highRemaining lowWidth
    bounded fits table feedback curve sameModulus point returned retained seedWithin
    (firstDifferenceWord curve first selectedPoint) bound first selectedPoint flags address
    conditions.1 conditions.2

/-- Compose both raw updates at their actual bounded operands and stored columns. -/
private lemma active_pair_column_from_raw_results :
    let source := Query.Sparse.Sequence.allocatedInputs same stream bounded fits table feedback
    ∀ firstPath : source.Outcome (services := services) 0,
    ∀ secondPath : source.Outcome (services := services) 1,
    let initial : Raw capacity :=
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        (coordinateWord curve first.x) (coordinateWord curve first.y) flags address
    let intermediate := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      (firstDifferenceWord curve first selectedPoint) (coordinateWord curve first.y) flags address
    let target := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      (firstDifferenceWord curve first selectedPoint)
      (secondDifferenceWord curve first selectedPoint)
      flags address
    (queryStages params within stream highRemaining lowWidth bounded fits
      (RuntimeTable.storedWordTable (source.parameters 0) store) 0 initial).2.2 = intermediate →
    (queryStages params within stream highRemaining lowWidth bounded fits
      (RuntimeTable.storedWordTable (source.parameters 1)
        (source.record params within 0 store firstPath).1) 1 intermediate).2.2 = target →
    RuntimeTable.CycleStorage (source.parameters 0) store (Arithmetic.Sparse.modulus params) →
    RuntimeTable.CycleStorage (source.parameters 1)
      (source.record params within 0 store firstPath).1 (Arithmetic.Sparse.modulus params) →
    HilbertOperator.applyVec
      (queryPairOperator params within source environment Reference store
        (firstPath, secondPath))
      (input_query_vector source Reference reference initial) =
      input_pair_scaled_vector source Reference reference target := by
  have bounds := @pair_operand_bounds params capacity curve sameModulus first selectedPoint
  intro source firstPath secondPath initial intermediate target firstRaw secondRaw storage0 storage1
  exact @input_pair_target_column params capacity ctx services within source store
    environment Reference reference (firstPath, secondPath) seedWithin
    (coordinateWord curve first.x)
    (coordinateWord curve first.y) (firstDifferenceWord curve first selectedPoint)
    (coordinateWord curve first.y) flags address bounds.1.1 bounds.1.2 bounds.2
    bounds.1.2 storage0 storage1 firstRaw target secondRaw

include point values

/-- The horizontal difference is the input to the vertical query on the returned store. -/
lemma original_two_query_column :
    let source := Query.Sparse.Sequence.allocatedInputs same stream bounded fits table feedback
    ∀ firstPath : source.Outcome (services := services) 0,
    ∀ secondPath : source.Outcome (services := services) 1,
    let initial : Raw capacity :=
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        (coordinateWord curve first.x) (coordinateWord curve first.y) flags address
    let lookup := selector capacity stream (highRemaining + lowWidth) bounded
    let top := (selectorCoordinates lookup initial).1
    let row := (selectorCoordinates lookup initial).2
    selectedPoint.toMathlib = (RuntimeTable.index top row).val • point →
    Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial = true →
    HilbertOperator.applyVec
      (queryPairOperator params within source environment Reference store
        (firstPath, secondPath))
      (input_query_vector source Reference reference initial) =
      input_pair_scaled_vector source Reference reference
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
          (firstDifferenceWord curve first selectedPoint)
          (secondDifferenceWord curve first selectedPoint) flags address) := by
  intro source firstPath secondPath initial lookup top row represented active
  have firstRaw := @original_first_result_raw params capacity ctx within same stream
    highRemaining lowWidth bounded fits table feedback curve sameModulus point store values
    seedWithin first selectedPoint flags address represented active
  have records := @actual_pair_storage_from_first_record params capacity ctx services within
    same stream highRemaining lowWidth bounded fits table feedback curve sameModulus point
    store values firstPath
  have secondRaw := @active_second_result_from_first_record params capacity ctx services
    within same stream highRemaining lowWidth bounded fits table feedback curve sameModulus point
    store seedWithin first selectedPoint flags address firstPath represented active records.1
  exact @active_pair_column_from_raw_results params capacity ctx services within same stream
    highRemaining lowWidth bounded fits table feedback curve sameModulus store seedWithin first
    selectedPoint flags address environment Reference reference firstPath secondPath firstRaw
    secondRaw records.2.1 records.2.2

end

variable (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
  (inputBound : input.val < Arithmetic.Sparse.modulus params)
  (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
  (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
    services).Environment) (Reference : Register) (reference : Reference.Index)

include point values inputBound numeratorBound in
lemma original_inactive_two_query_column :
    let source := Query.Sparse.Sequence.allocatedInputs same stream bounded fits table feedback
    ∀ firstPath : source.Outcome (services := services) 0,
    ∀ secondPath : source.Outcome (services := services) 1,
    let initial : Raw capacity :=
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        input numerator flags address
    Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial = false →
    @OriginalPairColumnAt params capacity ctx services within source store environment Reference
      reference firstPath secondPath initial initial := by
  intro source firstPath secondPath initial inactive
  have records := @actual_pair_storage_from_first_record params capacity ctx services within
    same stream highRemaining lowWidth bounded fits table feedback curve sameModulus point
    store values firstPath
  have column := @input_inactive_pair_vector_column params capacity ctx services within source
    store environment Reference reference firstPath secondPath seedWithin input numerator flags
    address inputBound numeratorBound records.2.1 records.2.2 inactive
  exact column

end
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
