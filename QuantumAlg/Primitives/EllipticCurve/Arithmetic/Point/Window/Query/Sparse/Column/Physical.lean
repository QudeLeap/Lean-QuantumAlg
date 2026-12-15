/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.Classical.EllipticCurve
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Column.Named
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Column.Widths
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Cleared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference

/-! # Actual physical column action on active and inactive original inputs -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

lemma physical_named_active_typed {params : Arithmetic.Sparse.Parameters}
    {capacity highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    {bounded : Nat.le (Nat.add highRemaining lowWidth) 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    (math : FixedWindowColumnMathData curve count Branch)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (sameWidth : data.physical.width = Nat.add highRemaining lowWidth)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (sourceBasis : ctx.register.Index)
    (domain : numericalInputDomain data.physical data.table math original.1 sourceBasis)
    (active : math.selection math.branch math.step = true)
    (paths : data.Paths (services := services)) (seed : Raw capacity)
    (named : Fin (Nat.pow 2 capacity)) (reference : Reference.Index) :
    data.namedActionVector environment Reference original paths (math.initial data.physical)
      seed named reference = data.predictionVector math Reference reference := by
  classical
  rcases domain with ⟨_, values, goodEvent, prefixValue, rowValue, represented, enabled⟩
  have good := (math.admissible_iff).mp goodEvent
  simp only [WindowProgramData.namedActionVector, WindowProgramData.predictionVector,
    FixedWindowColumnMathData.initial, FixedWindowColumnMathData.prediction, active, ↓reduceIte]
  exact original_good_cleared_division_column params data.physical highRemaining lowWidth
    bounded sameWidth data.fits data.table data.feedback curve sameModulus math.point
    original values count math.selection math.addend math.offset math.branch good math.step
    active math.first math.selected prefixValue (rowValue active) math.control math.work
    math.address environment Reference reference seed named paths.1 paths.2
    (by simpa only [FixedWindowColumnMathData.selectedValue,
        FixedWindowColumnMathData.currentPointAt, FixedWindowColumnMathData.runtimeIndexAt,
        selectorCoordinates, ClassicalAlgorithms.EllipticCurve.Point, HSMul.hSMul, instHSMul,
        FixedWindowColumnMathData.initial] using
        (represented active).trans
          (math.currentPoint_eq_at data.physical (Nat.add highRemaining lowWidth)
            bounded sameWidth))
    (by simpa only [FixedWindowColumnMathData.enabled, FixedWindowColumnMathData.initial,
        sameWidth] using enabled.trans active)

lemma physical_named_inactive_typed {params : Arithmetic.Sparse.Parameters}
    {capacity highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    {bounded : Nat.le (Nat.add highRemaining lowWidth) 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    (math : FixedWindowColumnMathData curve count Branch)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (sameWidth : data.physical.width = Nat.add highRemaining lowWidth)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (sourceBasis : ctx.register.Index)
    (domain : numericalInputDomain data.physical data.table math original.1 sourceBasis)
    (inactive : math.selection math.branch math.step = false)
    (paths : data.Paths (services := services)) (seed : Raw capacity)
    (named : Fin (Nat.pow 2 capacity)) (reference : Reference.Index) :
    data.namedActionVector environment Reference original paths (math.initial data.physical)
      seed named reference = data.predictionVector math Reference reference := by
  classical
  rcases domain with ⟨_, values, _, _, _, _, enabled⟩
  have inputBound :=
    @coordinate_word_sparse_bound capacity params curve sameModulus math.first.x
  have numeratorBound :=
    @coordinate_word_sparse_bound capacity params curve sameModulus math.first.y
  simp only [WindowProgramData.namedActionVector, WindowProgramData.predictionVector,
    FixedWindowColumnMathData.initial, FixedWindowColumnMathData.prediction,
    inactive, Bool.false_eq_true, ↓reduceIte, affineSeed]
  exact original_inactive_cleared_division_column params data.physical highRemaining lowWidth
    bounded sameWidth data.fits data.table data.feedback curve sameModulus math.point
    original values (coordinateWord curve math.first.x) (coordinateWord curve math.first.y)
    math.control math.work math.address inputBound numeratorBound environment Reference reference
    seed named paths.1 paths.2
    (by simpa only [FixedWindowColumnMathData.enabled, FixedWindowColumnMathData.initial,
        affineSeed, Seed.seeded, sameWidth] using enabled.trans inactive)

lemma physical_named_numerical_typed {params : Arithmetic.Sparse.Parameters}
    {capacity highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    {bounded : Nat.le (Nat.add highRemaining lowWidth) 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    (math : FixedWindowColumnMathData curve count Branch)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (sameWidth : data.physical.width = Nat.add highRemaining lowWidth)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (sourceBasis : ctx.register.Index)
    (domain : numericalInputDomain data.physical data.table math original.1 sourceBasis)
    (paths : data.Paths (services := services)) (seed : Raw capacity)
    (named : Fin (Nat.pow 2 capacity)) (reference : Reference.Index) :
    data.namedActionVector environment Reference original paths (math.initial data.physical)
      seed named reference = data.predictionVector math Reference reference := by
  classical
  by_cases active : math.selection math.branch math.step = true
  · exact physical_named_active_typed data math sameModulus sameWidth environment Reference
      original sourceBasis domain active paths seed named reference
  · exact physical_named_inactive_typed data math sameModulus sameWidth environment Reference
      original sourceBasis domain (Bool.eq_false_iff.mpr active) paths seed named reference

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
