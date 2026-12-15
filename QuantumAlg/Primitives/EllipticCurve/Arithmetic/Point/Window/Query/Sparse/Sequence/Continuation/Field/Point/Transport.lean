/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Column.Reset
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Operator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Column.Physical

/-! # Original input coordinates and exact naming of both complete Call paths

These internal equalities compute the actual inputs and actual operators.
The column consumer retains its original input-only domain and derives each
fact there; no caller supplies an execution or prepared-state certificate.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

private lemma point_original_represented
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    (math : FixedWindowColumnMathData curve count Branch)
    (width : Nat) (bounded : Nat.le width 15)
    (sameWidth : Eq (α := Nat) physical.width width)
    (represented : math.selectedValue = math.currentPoint physical) :
    let initial := affineSeed physical curve math.first
      (Inputs.firstDivisionControls math.control math.work) math.address
    let lookup := selector capacity physical.stream width bounded
    math.selected.toMathlib =
      SMul.smul (M := Nat) (α := ClassicalAlgorithms.EllipticCurve.Point curve)
        (RuntimeTable.index (selectorCoordinates lookup initial).1
          (selectorCoordinates lookup initial).2).val math.point := by
  simpa only [FixedWindowColumnMathData.selectedValue,
    FixedWindowColumnMathData.currentPointAt, FixedWindowColumnMathData.runtimeIndexAt,
    selectorCoordinates, ClassicalAlgorithms.EllipticCurve.Point, HSMul.hSMul, instHSMul,
    FixedWindowColumnMathData.initial, Inputs.firstDivisionControls] using
    represented.trans (math.currentPoint_eq_at physical width bounded sameWidth)

private lemma point_original_enabled
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    (math : FixedWindowColumnMathData curve count Branch)
    (width : Nat) (bounded : Nat.le width 15)
    (sameWidth : Eq (α := Nat) physical.width width)
    (flag : Bool) (enabled : Eq (α := Bool) (math.enabled physical) flag) :
    Control.digitEnabled capacity physical.stream width bounded
      (affineSeed physical curve math.first
        (Inputs.firstDivisionControls math.control math.work) math.address) = flag := by
  simpa only [FixedWindowColumnMathData.enabled, FixedWindowColumnMathData.initial,
    Inputs.firstDivisionControls, sameWidth] using enabled

end Query.Sparse.Source
namespace Query.Sparse.Inputs

private lemma full_point_word_operator_core_named
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Prod (Store ctx) (Prod services.HiddenState History))
    (paths : source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1)
    (firstSeed : Raw capacity)
    (firstReset : Call.ResetOutcome (services := services) physical.frame)
    (third : source.Outcome (services := services) 2)
    (secondSeed : Raw capacity)
    (secondReset : Call.ResetOutcome (services := services) physical.frame)
    (exceptional : source.Outcome (services := services) 3)
    (fourth : source.Outcome (services := services) 4)
    (fifth : source.Outcome (services := services) 5) :
    ∃ firstNamed secondNamed : Fin (Nat.pow 2 capacity),
      fullPointWordOperatorCore (services := services) physical source
        environment Reference original paths firstReset third secondReset
        exceptional fourth fifth =
      firstCompletePointWordOperator (services := services) physical source
        environment Reference original paths firstSeed firstNamed third
        secondSeed secondNamed exceptional fourth fifth := by
  classical
  obtain ⟨firstNamed, firstEq⟩ :=
    (Query.Sparse.Source.original_sparse_reset_path_bijective
      (services := services) params physical firstSeed).2 firstReset
  obtain ⟨secondNamed, secondEq⟩ :=
    (Query.Sparse.Source.original_sparse_reset_path_bijective
      (services := services) params physical secondSeed).2 secondReset
  refine ⟨firstNamed, secondNamed, ?_⟩
  have secondName : secondReset =
      Call.Sparse.Multiplication.multiplicationOutcomePath (services := services)
        physical secondSeed secondNamed :=
    secondEq.symm.trans
      (Call.Sparse.Multiplication.multiplicationOutcomePath_eq
        (services := services) physical secondSeed secondNamed).symm
  rw [← firstEq, secondName,
    full_point_word_operator_core_direct (services := services) physical source
      environment Reference original paths firstSeed firstNamed third secondSeed secondNamed
      exceptional fourth fifth]

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
