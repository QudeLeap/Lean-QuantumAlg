/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Inactive
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Action
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Transport

import Mathlib.Data.Fin.Tuple.Basic


/-!
# Complete Point columns on the original numerical domain

The active and inactive conclusions use their original field columns.
Two true reset-path surjections cover every measured Call outcome, and the
full arbitrary Reference stays in each vector. This is a column law;
actual source support and complete density fibers remain separate duties.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

/-- The original whole Point prediction uses independent active/off coordinate words. -/
private def pointVectorPrediction
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    (math : FixedWindowColumnMathData curve count Branch) (Reference : Register)
    (reference : Reference.Index) : HilbertVector (ctx.register.prod Reference) :=
  let words := WindowProgramData.pointPredictionWords math
  Inputs.originalPointWordAmplitude capacity •
    Call.Sparse.Division.vector physical
      (Seed.blank words.1 words.2 (Inputs.firstDivisionControls math.control math.work)
        (math.address, 0)) (Reference := Reference) reference




/-- The original inactive affine coordinates form the same canonical input DATA. -/
private def pointCanonicalInput
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {curve : CurveSpec capacity}
    {count : Nat} {Branch : Type} (math : FixedWindowColumnMathData curve count Branch)
    (sameModulus : Eq (α := Nat) (Arithmetic.Sparse.modulus params) curve.field.modulus) :
    CanonicalInput params capacity :=
  { input := coordinateWord curve math.first.x
    numerator := coordinateWord curve math.first.y
    control := math.control
    work := math.work
    address := math.address
    inputBound :=
      @coordinate_word_sparse_bound capacity params curve sameModulus math.first.x
    numeratorBound :=
      @coordinate_word_sparse_bound capacity params curve sameModulus math.first.y }

/-- Six independent original outcomes form one total dependent tuple without a condition. -/
private def packSixQueries (F : Fin 6 → Type)
    (first : F 0) (second : F 1) (third : F 2)
    (exceptional : F 3) (fourth : F 4) (fifth : F 5) : (index : Fin 6) → F index :=
  Fin.cons first (Fin.cons second (Fin.cons third
    (Fin.cons exceptional (Fin.cons fourth (Fin.cons fifth (fun index => Fin.elim0 index))))))

/-- Every choice of the original six values occurs at exactly its original coordinate. -/
private lemma pack_six_queries_coordinates (F : Fin 6 → Type)
    (first : F 0) (second : F 1) (third : F 2)
    (exceptional : F 3) (fourth : F 4) (fifth : F 5) :
    let queries := packSixQueries F first second third exceptional fourth fifth
    queries 0 = first ∧ queries 1 = second ∧ queries 2 = third ∧
      queries 3 = exceptional ∧ queries 4 = fourth ∧ queries 5 = fifth := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma window_named_point_active
    {params : (Arithmetic.Sparse.Parameters)} {capacity
      highRemaining lowWidth : (Nat)}
    {ctx : (RuntimeCtx .quantum)} {bounded : (Nat.le (Nat.add highRemaining lowWidth) 15)}
    (physical : (Call.Sparse.Parameters params capacity ctx))
    (fits : (Nat.le (Nat.pow 2 lowWidth) capacity))
    (table : (TableFrame ctx capacity (Nat.pow 2 (Nat.add (Nat.add
      highRemaining lowWidth) 1))))
    (feedback : (Sampling.Storage.Frame ctx capacity capacity
      (Nat.pow 2 lowWidth)))
    {services : (ClassicalOracleModel)} {curve :
      (CurveSpec capacity)} {count : (Nat)} {Branch : (Type)}
    (math : (FixedWindowColumnMathData curve count Branch))
    (sameModulus : (Eq (α := Nat) (Arithmetic.Sparse.modulus
      params) curve.field.modulus))
    (sameWidth : (Eq (α := Nat) physical.width (Nat.add
      highRemaining lowWidth)))
    (environment : ((Call.Control.model services).Environment))
      (Reference : (Register))
    {History : (Type)} (original : (Prod (Store ctx) (Prod services.HiddenState History)))
    (sourceBasis : (ctx.register.Index))
    (domain : (numericalInputDomain physical table math
      original.1 sourceBasis))
    (active : (Eq (α := Bool) (math.selection math.branch
      math.step) true)) :
    (
    let source := Sequence.allocatedInputs physical.sameWires physical.stream
      bounded fits table feedback
    ∀ (queries : (occurrence : Fin 6) →
        source.Outcome (services := services) occurrence)
      (firstSeed : Raw capacity) (firstNamed : Fin (Nat.pow 2 capacity))
      (secondSeed : Raw capacity) (secondNamed : Fin (Nat.pow 2 capacity))
      (reference : Reference.Index),
    Inputs.namedPointReferenceAction (services := services) physical source
      environment Reference original queries firstSeed firstNamed secondSeed secondNamed
      (math.initial physical) reference = pointVectorPrediction physical math Reference reference
      ) := by
  intro source queries firstSeed firstNamed secondSeed secondNamed reference
  classical
  unfold Inputs.namedPointReferenceAction
  rcases domain with ⟨_, values, goodEvent, prefixValue, rowValue, represented, enabled⟩
  have good := math.admissible_iff.mp goodEvent
  simp only [pointVectorPrediction,
    WindowProgramData.pointPredictionWords, FixedWindowColumnMathData.initial, active, ↓reduceIte]
  exact original_good_complete_point_field_column params physical highRemaining lowWidth
    bounded sameWidth fits table feedback curve sameModulus math.point original
    values count math.selection math.addend math.offset math.branch good math.step active
    math.first math.selected prefixValue (rowValue active) math.control math.work math.address
    environment Reference reference firstSeed firstNamed (queries 0) (queries 1) (queries 2)
      secondSeed
    secondNamed (queries 3) (queries 4) (queries 5)
    (point_original_represented physical math (Nat.add highRemaining lowWidth)
      bounded sameWidth (represented active))
    (point_original_enabled physical math (Nat.add highRemaining lowWidth)
      bounded sameWidth true (enabled.trans active))

private lemma window_named_point_inactive
    {params : (Arithmetic.Sparse.Parameters)} {capacity
      highRemaining lowWidth : (Nat)}
    {ctx : (RuntimeCtx .quantum)} {bounded : (Nat.le (Nat.add highRemaining lowWidth) 15)}
    (physical : (Call.Sparse.Parameters params capacity ctx))
    (fits : (Nat.le (Nat.pow 2 lowWidth) capacity))
    (table : (TableFrame ctx capacity (Nat.pow 2 (Nat.add (Nat.add
      highRemaining lowWidth) 1))))
    (feedback : (Sampling.Storage.Frame ctx capacity capacity
      (Nat.pow 2 lowWidth)))
    {services : (ClassicalOracleModel)} {curve :
      (CurveSpec capacity)} {count : (Nat)} {Branch : (Type)}
    (math : (FixedWindowColumnMathData curve count Branch))
    (sameModulus : (Eq (α := Nat) (Arithmetic.Sparse.modulus
      params) curve.field.modulus))
    (sameWidth : (Eq (α := Nat) physical.width (Nat.add
      highRemaining lowWidth)))
    (environment : ((Call.Control.model services).Environment))
      (Reference : (Register))
    {History : (Type)} (original : (Prod (Store ctx) (Prod services.HiddenState History)))
    (sourceBasis : (ctx.register.Index))
    (domain : (numericalInputDomain physical table math
      original.1 sourceBasis))
    (inactive : (Eq (α := Bool) (math.selection math.branch
      math.step) false)) :
    (
    let source := Sequence.allocatedInputs physical.sameWires physical.stream
      bounded fits table feedback
    ∀ (queries : (occurrence : Fin 6) →
        source.Outcome (services := services) occurrence)
      (firstSeed : Raw capacity) (firstNamed : Fin (Nat.pow 2 capacity))
      (secondSeed : Raw capacity) (secondNamed : Fin (Nat.pow 2 capacity))
      (reference : Reference.Index),
    Inputs.namedPointReferenceAction (services := services) physical source
      environment Reference original queries firstSeed firstNamed secondSeed secondNamed
      (math.initial physical) reference = pointVectorPrediction physical math Reference reference
      ) := by
  intro source queries firstSeed firstNamed secondSeed secondNamed reference
  classical
  unfold Inputs.namedPointReferenceAction
  rcases domain with ⟨_, values, _, _, _, _, enabled⟩
  let canonical : CanonicalInput params capacity :=
    pointCanonicalInput math sameModulus
  simp only [pointVectorPrediction,
    WindowProgramData.pointPredictionWords, FixedWindowColumnMathData.initial,
    inactive, Bool.false_eq_true, ↓reduceIte, affineSeed]
  exact original_inactive_complete_point_column params physical highRemaining lowWidth
    bounded sameWidth fits table feedback curve sameModulus math.point original
    values canonical environment Reference reference firstSeed firstNamed (queries 0) (queries 1)
      (queries 2)
    secondSeed secondNamed (queries 3) (queries 4) (queries 5)
    (by simpa only [FixedWindowColumnMathData.enabled, FixedWindowColumnMathData.initial,
        affineSeed, Seed.seeded, sameWidth, canonical, pointCanonicalInput,
        Inputs.firstDivisionControls] using enabled.trans inactive)

private lemma window_named_point_numerical
    {params : (Arithmetic.Sparse.Parameters)} {capacity
      highRemaining lowWidth : (Nat)}
    {ctx : (RuntimeCtx .quantum)} {bounded : (Nat.le (Nat.add highRemaining lowWidth) 15)}
    (physical : (Call.Sparse.Parameters params capacity ctx))
    (fits : (Nat.le (Nat.pow 2 lowWidth) capacity))
    (table : (TableFrame ctx capacity (Nat.pow 2 (Nat.add (Nat.add
      highRemaining lowWidth) 1))))
    (feedback : (Sampling.Storage.Frame ctx capacity capacity
      (Nat.pow 2 lowWidth)))
    {services : (ClassicalOracleModel)} {curve :
      (CurveSpec capacity)} {count : (Nat)} {Branch : (Type)}
    (math : (FixedWindowColumnMathData curve count Branch))
    (sameModulus : (Eq (α := Nat) (Arithmetic.Sparse.modulus
      params) curve.field.modulus))
    (sameWidth : (Eq (α := Nat) physical.width (Nat.add
      highRemaining lowWidth)))
    (environment : ((Call.Control.model services).Environment))
      (Reference : (Register))
    {History : (Type)} (original : (Prod (Store ctx) (Prod services.HiddenState History)))
    (sourceBasis : (ctx.register.Index))
    (domain : (numericalInputDomain physical table math
      original.1 sourceBasis)) :
    (
    let source := Sequence.allocatedInputs physical.sameWires physical.stream
      bounded fits table feedback
    ∀ (queries : (occurrence : Fin 6) →
        source.Outcome (services := services) occurrence)
      (firstSeed : Raw capacity) (firstNamed : Fin (Nat.pow 2 capacity))
      (secondSeed : Raw capacity) (secondNamed : Fin (Nat.pow 2 capacity))
      (reference : Reference.Index),
    Inputs.namedPointReferenceAction (services := services) physical source
      environment Reference original queries firstSeed firstNamed secondSeed secondNamed
      (math.initial physical) reference = pointVectorPrediction physical math Reference reference
      ) := by
  intro source queries firstSeed firstNamed secondSeed secondNamed reference
  classical
  by_cases active : Eq (α := Bool) (math.selection math.branch math.step) true
  · exact window_named_point_active
      (highRemaining := highRemaining) (lowWidth := lowWidth) (bounded := bounded)
      physical fits table feedback math sameModulus sameWidth environment Reference
      original sourceBasis domain active queries firstSeed firstNamed secondSeed secondNamed
        reference
  · exact window_named_point_inactive
      (highRemaining := highRemaining) (lowWidth := lowWidth) (bounded := bounded)
      physical fits table feedback math sameModulus sameWidth environment Reference original
        sourceBasis
      domain (Bool.eq_false_iff.mpr active) queries firstSeed firstNamed secondSeed secondNamed
        reference

/-- Every actual path of both Calls has the same independent whole Point column on the domain. -/
private lemma window_full_point_numerical_vector
    {params : (Arithmetic.Sparse.Parameters)} {capacity
      highRemaining lowWidth : (Nat)}
    {ctx : (RuntimeCtx .quantum)} {bounded : (Nat.le (Nat.add highRemaining lowWidth) 15)}
    (physical : (Call.Sparse.Parameters params capacity ctx))
    (fits : (Nat.le (Nat.pow 2 lowWidth) capacity))
    (table : (TableFrame ctx capacity (Nat.pow 2 (Nat.add (Nat.add
      highRemaining lowWidth) 1))))
    (feedback : (Sampling.Storage.Frame ctx capacity capacity
      (Nat.pow 2 lowWidth)))
    {services : (ClassicalOracleModel)} {curve :
      (CurveSpec capacity)} {count : (Nat)} {Branch : (Type)}
    (math : (FixedWindowColumnMathData curve count Branch))
    (sameModulus : (Eq (α := Nat) (Arithmetic.Sparse.modulus
      params) curve.field.modulus))
    (sameWidth : (Eq (α := Nat) physical.width (Nat.add
      highRemaining lowWidth)))
    (environment : ((Call.Control.model services).Environment))
      (Reference : (Register))
    {History : (Type)} (original : (Prod (Store ctx) (Prod services.HiddenState History)))
    (basis : ((ctx.register.prod Reference).Index))
    (domain : (numericalInputDomain physical table math
      original.1 basis.1)) :
    (
    let source := Sequence.allocatedInputs physical.sameWires physical.stream
      bounded fits table feedback
    ∀ (queries : (occurrence : Fin 6) →
        source.Outcome (services := services) occurrence)
      (_firstSeed : Raw capacity)
      (firstReset : Call.ResetOutcome (services := services) physical.frame)
      (_secondSeed : Raw capacity)
      (secondReset : Call.ResetOutcome (services := services) physical.frame),
    Inputs.fullPointBasisAction (services := services) physical source
      environment Reference original queries firstReset secondReset basis =
      pointVectorPrediction physical math Reference basis.2 ) := by
  intro source queries firstSeed firstReset secondSeed secondReset
  classical
  unfold Inputs.fullPointBasisAction
  obtain ⟨firstNamed, secondNamed, operatorEq⟩ :=
    Inputs.full_point_word_operator_core_named (services := services) physical source
      environment Reference original (queries 0, queries 1) firstSeed firstReset (queries 2)
      secondSeed secondReset (queries 3) (queries 4) (queries 5)
  have vector : input_query_vector source Reference basis.2 (math.initial physical) =
      (NormalizedVector.ket basis : HilbertVector (ctx.register.prod Reference)) :=
    physical_reference_vector_eq_ket physical Reference (math.initial physical)
      basis domain.1
  have named := window_named_point_numerical
    (highRemaining := highRemaining) (lowWidth := lowWidth) (bounded := bounded)
    physical fits table feedback math sameModulus sameWidth environment Reference
    original basis.1 domain queries firstSeed firstNamed secondSeed secondNamed basis.2
  exact Inputs.point_apply_vector_transport (R := ctx.register.prod Reference)
    operatorEq vector named

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
