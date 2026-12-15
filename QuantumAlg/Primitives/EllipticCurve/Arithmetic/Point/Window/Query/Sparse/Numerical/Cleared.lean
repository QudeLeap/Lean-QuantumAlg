/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Pair.Vector

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference

import all QuantumAlg.Core.Base.Gate.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Named
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Paths
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Division
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Labels

/-! # Actual sparse numerical cleared -/

/-! # The same original-good numerical Call clears Enable through the literal native inverse. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

lemma original_good_cleared_division_column (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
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
      (source.clearedDivisionOperator physical environment Reference original
        (firstPath, secondPath) seed outcome)
      (input_query_vector source Reference reference initial) =
      Query.Sparse.predictedClearedNumericalVector physical curve first selectedPoint
        (control, (false, work)) address (Reference := Reference) reference := by
  intro source firstPath secondPath initial lookup top row represented active
  have action := original_good_enabled_division_column params physical highRemaining lowWidth
    bounded sameWidth fits table feedback curve sameModulus point original values count selection
      addend offset branch good step goodActive first selectedPoint prefixValue rowValue
      control work address environment Reference reference seed outcome firstPath secondPath
      represented active
  have clear := original_clear_predicted_numerical_vector physical curve first selectedPoint
    (control, (false, work)) address environment
    (source.actualDivisionRecord physical original (firstPath, secondPath) seed outcome).1 reference
  exact HilbertOperator.applyVec_two_exact action clear

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # Actual inactive two-query/full Call clears Enable through the literal native inverse. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

lemma original_inactive_cleared_division_column (params : Arithmetic.Sparse.Parameters)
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
    let initial := Query.Sparse.Seed.seeded physical input numerator
      (control, (false, work)) (address, 0)
    Control.digitEnabled capacity physical.stream (Nat.add highRemaining lowWidth) bounded initial =
      false →
    HilbertOperator.applyVec
      (source.clearedDivisionOperator physical environment Reference original
        (firstPath, secondPath) seed outcome)
      (input_query_vector source Reference reference initial) =
      Query.Sparse.predictedInactiveClearedNumericalVector physical input numerator
        (control, (false, work)) address (Reference := Reference) reference := by
  intro source firstPath secondPath initial inactive
  have action := original_inactive_enabled_division_column (services := services) params physical
    highRemaining lowWidth bounded sameWidth fits table feedback curve sameModulus point original
    values input numerator control work address inputBound numeratorBound environment Reference
    reference seed outcome firstPath secondPath inactive
  have clear := original_clear_predicted_inactive_vector (services := services) physical
    input numerator (control, (false, work)) address environment
    (source.actualDivisionRecord physical original (firstPath, secondPath) seed outcome).1 reference
  exact HilbertOperator.applyVec_two_exact action clear

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
