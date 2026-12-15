/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Numerical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.SeedH.Blocks

/-! # Numerical completion on the retained seed and Hadamard paths -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
open ClassicalAlgorithms.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

/-- Incoming history together with both original Seed/H paths. -/
private abbrev SeedHCallbackHistory (History : Type) : Type :=
  Prod History (Prod Unit Unit)

/-- Apply the actual numerical Point column at one original input label. -/
private lemma labelled_point_numerical_column
    {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
    {Reference : Register} {History : Type}
    {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    (labels : (Store ctx × (services.HiddenState × History)) →
      (ctx.register.prod Reference).Index → FixedWindowColumnMathData curve count Branch)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (sameWidth : data.physical.width = highRemaining + lowWidth)
    (record : Store ctx × (services.HiddenState × History))
    (outcome) (basis : (ctx.register.prod Reference).Index)
    (domain : numericalInputDomain data.physical data.table (labels record basis) record.1
      basis.1) :
    HilbertOperator.applyVec
      (Inputs.pointCompleteOperator (services := services) data.physical data.source environment
        Reference record outcome)
      (NormalizedVector.ket basis : HilbertVector (ctx.register.prod Reference)) =
      pointVectorPrediction data.physical (labels record basis) Reference basis.2 := by
  let math := labels record basis
  exact @window_actual_full_point_numerical_action params capacity highRemaining lowWidth ctx
    bounded data services curve count Branch math sameModulus sameWidth environment Reference
    History record outcome basis domain

/-- The actual numerical callback with both original Seed/H unit paths. -/
private lemma seedH_labelled_numerical_column
    {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
    {Reference : Register} {History : Type}
    {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    (labels : (Store ctx × (services.HiddenState × SeedHCallbackHistory History)) →
      (ctx.register.prod Reference).Index → FixedWindowColumnMathData curve count Branch)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (sameWidth : data.physical.width = highRemaining + lowWidth) :
    ∀ (record : Store ctx × (services.HiddenState × SeedHCallbackHistory History))
      outcome (basis : (ctx.register.prod Reference).Index),
      numericalInputDomain data.physical data.table (labels record basis) record.1 basis.1 →
      HilbertOperator.applyVec
        (Inputs.pointCompleteOperator (services := services) data.physical data.source environment
          Reference record outcome)
        (NormalizedVector.ket basis : HilbertVector (ctx.register.prod Reference)) =
        pointVectorPrediction data.physical (labels record basis) Reference basis.2 := by
  let fullHistory := SeedHCallbackHistory History
  exact @labelled_point_numerical_column params capacity highRemaining lowWidth ctx bounded
    data services environment Reference fullHistory curve count Branch labels sameModulus sameWidth

/-- The numerical domain of the actual label at one retained Seed/H input column. -/
private abbrev seedHLabelledNumericalDomain
    {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} {Reference : Register} {History : Type}
    {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    (labels : (Store ctx × (services.HiddenState × SeedHCallbackHistory History)) →
      (ctx.register.prod Reference).Index → FixedWindowColumnMathData curve count Branch)
    (record : Store ctx × (services.HiddenState × SeedHCallbackHistory History))
    (basis : (ctx.register.prod Reference).Index) : Prop :=
  numericalInputDomain data.physical data.table (labels record basis) record.1 basis.1

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel} {Reference : Register} {History : Type}
  [historyFinite : Fintype History]
  (seedH : SeedHExecutionSource params capacity ctx services Reference History)
  {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
  (labels : (Store ctx × (services.HiddenState × SeedHCallbackHistory History)) →
    (ctx.register.prod Reference).Index → FixedWindowColumnMathData curve count Branch)
  (selected : (Store ctx × (services.HiddenState × SeedHCallbackHistory History)) →
    (ctx.register.prod Reference).Index → Prop)

/-- The original numerical domain completes every actual Seed/H full Point fiber. -/
private lemma point_seedH_numerical_completion
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (sameWidth : data.physical.width = Nat.add highRemaining lowWidth)
    (supported : ∀ record basis, selected record basis →
      ¬numericalInputDomain data.physical data.table (labels record basis) record.1 basis.1 →
      (seedH.fullActualBlocks record).matrix basis basis = 0) :
    Inputs.pointSeedHNativeBlocks data.physical data.source Reference seedH =
      pointSeedHCompletedBlocks data seedH
        (fun record basis => pointVectorPrediction data.physical (labels record basis)
          Reference basis.2) selected :=
  pointRetainedKrausFiber_completion (R := ctx.register.prod Reference) seedH.fullActualBlocks
    (Inputs.pointCompleteRecord (services := services) (History := SeedHCallbackHistory History)
      data.physical data.source)
    (Inputs.pointCompleteOperator (services := services) (History := SeedHCallbackHistory History)
      data.physical data.source seedH.environment Reference)
    (fun record basis => pointVectorPrediction data.physical (labels record basis)
      Reference basis.2) selected
    (@seedHLabelledNumericalDomain params capacity highRemaining lowWidth ctx bounded
      data services Reference History curve count Branch labels)
    supported
    (@seedH_labelled_numerical_column params capacity highRemaining lowWidth ctx bounded
      data services seedH.environment Reference History curve count Branch labels sameModulus
      sameWidth)

end Query.Sparse.Source

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
