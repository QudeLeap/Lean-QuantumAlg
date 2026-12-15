/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Pair.Vector

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Reference
import all QuantumAlg.Core.Base.Gate.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Named
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Paths
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Call
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Enable
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Labels
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Enabled
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Second
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Vectors

/-! # Actual sparse numerical division -/

/-! # Actual returned-Store queries, literal Enable and the full original-good numerical Call. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

section

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : Call.Sparse.Parameters params capacity ctx)
  (highRemaining lowWidth : Nat) (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
    (sameWidth : physical.width = Nat.add highRemaining lowWidth)
    (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
  (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
    (Nat.pow 2 (Nat.add (Nat.add highRemaining lowWidth) 1)))
    (feedback : Sampling.Storage.Frame ctx capacity capacity (Nat.pow 2 lowWidth))
  (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (point : ClassicalAlgorithms.EllipticCurve.Point curve)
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

include sameWidth sameModulus values good goodActive prefixValue rowValue in
lemma original_good_enabled_division_column :
    let source := Query.Sparse.Sequence.allocatedInputs physical.sameWires physical.stream
      bounded fits table feedback
    ∀ firstPath : source.Outcome (services := services) 0,
    ∀ secondPath : source.Outcome (services := services) 1,
    let initial : Raw capacity :=
      Query.Sparse.affineSeed physical curve first (control, (false, work)) address
    let lookup := selector capacity physical.stream (Nat.add highRemaining lowWidth) bounded
    let top := (selectorCoordinates lookup initial).1
    let row := (selectorCoordinates lookup initial).2
    selectedPoint.toMathlib =
      SMul.smul (M := Nat) (α := ClassicalAlgorithms.EllipticCurve.Point curve)
        (RuntimeTable.index top row).val point →
    Control.digitEnabled capacity physical.stream (Nat.add highRemaining lowWidth) bounded
      initial = true →
    HilbertOperator.applyVec
      (source.enabledDivisionOperator physical environment Reference original
        (firstPath, secondPath) seed outcome)
      (input_query_vector source Reference reference initial) =
      Query.Sparse.predictedNumericalVector physical curve first selectedPoint
        (control, (false, work)) address (Reference := Reference) reference := by
  intro source firstPath secondPath initial lookup top row represented active
  let flags : Frame.Controls := (control, (false, work))
  have queries := @original_enabled_query_column params capacity ctx services physical
    highRemaining lowWidth bounded fits table feedback curve sameModulus point original.1
    values first selectedPoint flags address environment Reference reference firstPath secondPath
    represented active
  unfold input_pair_scaled_vector input_query_vector at queries
  have selected := @original_affine_selected_after_two_literal params capacity ctx physical
    curve first selectedPoint flags address highRemaining lowWidth bounded sameWidth active
  let returned := @Query.Sparse.Inputs.enabledQueryOriginal params capacity ctx physical source
    services History original (firstPath, secondPath)
  have call := original_good_actual_call_vector
    (capacity := capacity) (ctx := ctx) (services := services)
    params physical curve sameModulus count selection
    addend offset branch good step goodActive first selectedPoint prefixValue rowValue control work
    address selected environment Reference returned seed outcome reference
  have composed := HilbertOperator.applyVec_two (R := ctx.register.prod Reference) queries call
  exact composed

end
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # Literal clear Enable acts on the independently predicted full numerical vector. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit ClassicalAlgorithms.EllipticCurve
noncomputable section

lemma original_clear_predicted_numerical_vector {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx) (curve : CurveSpec capacity)
    (first selectedPoint : AffinePoint curve.curve) (flags : Frame.Controls) (address : Address)
    (environment : (Call.Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        (physical.nativeOperator
          (Enable.inverseProgram capacity physical.stream physical.width physical.widthBound)
          environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (Query.Sparse.predictedNumericalVector physical curve first selectedPoint flags address
        (Reference := Reference) reference) =
      Query.Sparse.predictedClearedNumericalVector physical curve first selectedPoint flags address
        (Reference := Reference) reference := by
  unfold Query.Sparse.predictedNumericalVector Query.Sparse.predictedClearedNumericalVector
  unfold Query.Sparse.windowReferenceVector
  rw [HilbertOperator.applyVec_smul]
  exact congrArg (fun vector : HilbertVector (ctx.register.prod Reference) =>
    NormalizedVector.rootThreeFactorsAmplitude capacity • vector)
    (original_clear_enable_native_reference physical environment store
      (Query.Sparse.numericalDifference physical curve first selectedPoint flags address) reference)

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # Complete actual inactive two-query/Enable/full numerical Call, with every real record. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

lemma original_inactive_enabled_division_column (params : Arithmetic.Sparse.Parameters)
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
    (input numerator : Fin (Nat.pow 2 capacity)) (control work : Bool) (address : Address)
    (inputBound : Nat.lt input.val (Arithmetic.Sparse.modulus params))
    (numeratorBound : Nat.lt numerator.val (Arithmetic.Sparse.modulus params))
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (reference : Reference.Index) (seed : Raw capacity) (outcome : Fin (Nat.pow 2 capacity)) :
    let source := Query.Sparse.Sequence.allocatedInputs physical.sameWires physical.stream
      bounded fits table feedback
    ∀ firstPath : source.Outcome (services := services) 0,
    ∀ secondPath : source.Outcome (services := services) 1,
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      physical.inversionWithin input numerator (control, (false, work)) address
    Control.digitEnabled capacity physical.stream (Nat.add highRemaining lowWidth) bounded initial =
      false →
    HilbertOperator.applyVec
      (source.enabledDivisionOperator physical environment Reference original
        (firstPath, secondPath) seed outcome)
      (input_query_vector source Reference reference initial) =
      Query.Sparse.predictedInactiveNumericalVector physical input numerator
        (control, (false, work)) address (Reference := Reference) reference := by
  intro source firstPath secondPath initial inactive
  have queries := original_inactive_enabled_query_column (services := services) params physical
    highRemaining lowWidth bounded fits table feedback curve sameModulus point original.1 values
    input numerator (control, (false, work)) address inputBound numeratorBound environment Reference
    reference firstPath secondPath inactive
  unfold input_pair_scaled_vector input_query_vector at queries
  have inactivePhysical : Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound initial = false := by
    simpa only [sameWidth] using inactive
  have call := original_inactive_actual_call_vector (services := services) params physical
    input numerator control work address inactivePhysical environment Reference
    (source.enabledQueryOriginal physical original (firstPath, secondPath)) seed outcome reference
  exact HilbertOperator.applyVec_two queries call

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # Literal clear Enable acts on the independently predicted full numerical vector. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit
noncomputable section

lemma original_clear_predicted_inactive_vector {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (environment : (Call.Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        (physical.nativeOperator
          (Enable.inverseProgram capacity physical.stream physical.width physical.widthBound)
          environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (Query.Sparse.predictedInactiveNumericalVector physical input numerator flags address
        (Reference := Reference) reference) =
      Query.Sparse.predictedInactiveClearedNumericalVector physical input numerator flags address
        (Reference := Reference) reference := by
  unfold Query.Sparse.predictedInactiveNumericalVector
    Query.Sparse.predictedInactiveClearedNumericalVector
  unfold Query.Sparse.inactiveClearedNumericalLabel
  unfold Query.Sparse.windowReferenceVector
  rw [HilbertOperator.applyVec_smul]
  exact congrArg (fun vector : HilbertVector (ctx.register.prod Reference) =>
    NormalizedVector.rootThreeFactorsAmplitude capacity • vector)
    (original_clear_enable_native_reference (services := services) (Reference := Reference)
      physical environment store
      (Query.Sparse.inactiveNumericalLabel physical input numerator flags address) reference)

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
