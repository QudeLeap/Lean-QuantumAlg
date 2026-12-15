/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.First
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Pair.Vector
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Reference
import all QuantumAlg.Core.Base.Gate.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Named
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Paths
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Enable
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Labels
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Second
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Seed

/-! # Actual sparse numerical query enabled -/

/-! # The actual paid first query returns the entire seed with the original X difference. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

/-- Apply the actual native Enable to any complete target proved for this pair of outcomes. -/
private lemma enabled_query_column_from_pair (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Query.Sparse.Inputs
      capacity ctx) (environment : (Call.Control.model services).Environment)
    (Reference : Register) (reference : Reference.Index) (store : Store ctx)
    (paths : source.Outcome (services := services) 0 × source.Outcome (services := services) 1)
    (initial target : Raw capacity)
    (queries : HilbertOperator.applyVec
      (queryPairOperator params physical.within source environment Reference store paths)
      (input_query_vector source Reference reference initial) =
        input_pair_scaled_vector source Reference reference target) :
    HilbertOperator.applyVec
      (source.enabledQueryOperator physical environment Reference store paths)
      (input_query_vector source Reference reference initial) =
      input_pair_scaled_vector source Reference reference
        (Enable.step capacity physical.stream physical.width physical.widthBound target) := by
  unfold Query.Sparse.Inputs.enabledQueryOperator
  unfold queryPairOperator at queries
  rw [HilbertOperator.mul_applyVec, queries]
  unfold input_pair_scaled_vector
  rw [HilbertOperator.applyVec_smul]
  exact congrArg (fun vector : HilbertVector (ctx.register.prod Reference) =>
    ((NormalizedVector.invSqrt2 : ℂ) ^ capacity *
      (NormalizedVector.invSqrt2 : ℂ) ^ capacity) • vector)
    (original_enable_native_reference (services := services) (Reference := Reference)
      physical environment (source.twoQueryRecord physical store paths).1 target reference)

section

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : Call.Sparse.Parameters params capacity ctx)
  (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
  (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
    (2 ^ (highRemaining + lowWidth + 1)))
    (feedback : Sampling.Storage.Frame ctx capacity capacity (2 ^ lowWidth))
  (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (point : ClassicalAlgorithms.EllipticCurve.Point curve) (store : Store ctx)
  (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
    curve table point store)
  (first selectedPoint : AffinePoint curve.curve)
    (flags : Frame.Controls) (address : Address)
  (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
    services).Environment) (Reference : Register) (reference : Reference.Index)

include sameModulus values in
lemma original_enabled_query_column :
    let source := Query.Sparse.Sequence.allocatedInputs physical.sameWires physical.stream
      bounded fits table feedback
    ∀ firstPath : source.Outcome (services := services) 0,
    ∀ secondPath : source.Outcome (services := services) 1,
    let initial : Raw capacity :=
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
        (coordinateWord curve first.x) (coordinateWord curve first.y) flags address
    let lookup := selector capacity physical.stream (highRemaining + lowWidth) bounded
    let top := (selectorCoordinates lookup initial).1
    let row := (selectorCoordinates lookup initial).2
    selectedPoint.toMathlib = (RuntimeTable.index top row).val • point →
    Control.digitEnabled capacity physical.stream (highRemaining + lowWidth) bounded
      initial = true →
    HilbertOperator.applyVec
      (source.enabledQueryOperator physical environment Reference store (firstPath, secondPath))
      (input_query_vector source Reference reference initial) =
      input_pair_scaled_vector source Reference reference
        (Enable.step capacity physical.stream physical.width physical.widthBound
          (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
            (firstDifferenceWord curve first selectedPoint)
            (secondDifferenceWord curve first selectedPoint) flags address)) := by
  intro source firstPath secondPath initial lookup top row represented active
  have queries := @original_two_query_column params capacity ctx services physical.within
    physical.sameWires physical.stream highRemaining lowWidth bounded fits table feedback curve
    sameModulus point store values physical.inversionWithin first selectedPoint flags address
    environment Reference reference firstPath secondPath represented active
  let target : Raw capacity :=
    seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
      (firstDifferenceWord curve first selectedPoint)
      (secondDifferenceWord curve first selectedPoint) flags address
  have column := @enabled_query_column_from_pair params capacity ctx services physical source
    environment Reference reference store (firstPath, secondPath) initial target queries
  exact column

end
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # The actual inactive two-query returned Store feeds the literal native Enable. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

lemma original_inactive_enabled_query_column (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (2 ^ (highRemaining + lowWidth + 1)))
    (feedback : Sampling.Storage.Frame ctx capacity capacity (2 ^ lowWidth))
    (curve : CurveSpec capacity) (sameModulus : Arithmetic.Sparse.modulus params =
      curve.field.modulus) (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    (store : Store ctx)
    (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
      curve table point store)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (reference : Reference.Index) :
    let source := Query.Sparse.Sequence.allocatedInputs physical.sameWires physical.stream
      bounded fits table feedback
    ∀ firstPath : source.Outcome (services := services) 0,
    ∀ secondPath : source.Outcome (services := services) 1,
    let initial : Raw capacity :=
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
        input numerator flags address
    Control.digitEnabled capacity physical.stream (highRemaining + lowWidth) bounded initial =
      false →
    HilbertOperator.applyVec
      (source.enabledQueryOperator physical environment Reference store (firstPath, secondPath))
      (input_query_vector source Reference reference initial) =
      input_pair_scaled_vector source Reference reference
        (Enable.step capacity physical.stream physical.width physical.widthBound initial) := by
  intro source firstPath secondPath initial inactive
  have queries := @original_inactive_two_query_column params capacity ctx services physical.within
    physical.sameWires physical.stream highRemaining lowWidth bounded fits table feedback curve
    sameModulus point store values physical.inversionWithin input numerator flags address
    inputBound numeratorBound environment Reference reference firstPath secondPath inactive
  exact @enabled_query_column_from_pair params capacity ctx services physical source
    environment Reference reference store (firstPath, secondPath) initial initial queries

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
