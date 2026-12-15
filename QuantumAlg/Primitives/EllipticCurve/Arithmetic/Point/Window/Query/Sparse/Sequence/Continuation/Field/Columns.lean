/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Selection
import all QuantumAlg.Primitives.EllipticCurve.PointAddition.Measured.Field.Columns.Transport
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Storage

/-!
# The same actual selected table word on its original curve at the bank modulus

The complete original table value and represented affine row supply the
five independent mathematical columns. The curve and that same point
are transported together through the existing modulus equality. This
uses the actual word read, without a child action or execution premise.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve

private lemma word_field_eq {modulus capacity : Nat}
    {first second : Fin (Nat.pow 2 capacity)} (same : first = second) :
    (first.val : ZMod modulus) = (second.val : ZMod modulus) := by
  exact congrArg (fun word : Fin (Nat.pow 2 capacity) => (word.val : ZMod modulus)) same

/-- The original five independent prime-field column values of the same affine point. -/
def pointFieldColumns {p : Nat} (curve : PrimeFieldShortWeierstrass p) [Fact p.Prime]
    (point : AffinePoint curve) (column : Fin 5) : ZMod p :=
  ![-point.x, -point.y, 3 * point.x,
    -MeasuredPointAddition.exceptionalSlope curve point, point.x + 1] column

private lemma table_point_word_at_modulus {capacity : Nat} (curve : CurveSpec capacity)
    (target : Nat) (sameModulus : curve.field.modulus = target)
    (point : AffinePoint curve.curve) (column : Fin 5) (word : Fin (Nat.pow 2 capacity))
    (read : (word.val : ZMod curve.field.modulus) =
      ClassicalRoutines.EllipticCurve.WindowTables.pointFiveColumns curve point.toMathlib column) :
    let transported := MeasuredPointAddition.affineAtModulus curve sameModulus point
    let transportedCurve := MeasuredPointAddition.curveAtModulus curve sameModulus
    letI : Fact target.Prime := ⟨transportedCurve.prime⟩
    ((word.val : ZMod target)) =
      pointFieldColumns transportedCurve transported column := by
  subst target
  intro transported transportedCurve
  let : NeZero curve.field.modulus := ⟨curve.curve.prime.ne_zero⟩
  change (word.val : ZMod curve.field.modulus) =
    ClassicalRoutines.EllipticCurve.WindowTables.fiveColumns curve point.x point.y column at read
  have columns := MeasuredPointAddition.fiveColumns_cast_modulus curve
    curve.field.modulus rfl point column
  change ((ClassicalRoutines.EllipticCurve.WindowTables.fiveColumns
    curve point.x point.y column).val : ZMod curve.field.modulus) =
      pointFieldColumns curve.curve point column at columns
  rw [ZMod.natCast_zmod_val] at columns
  exact read.trans columns

/-- The same actual selected source word gives the original transported affine column. -/
lemma selected_stored_affine_column_field {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} (curve : CurveSpec capacity) (target : Nat)
    (sameModulus : curve.field.modulus = target)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (Nat.pow 2 (Nat.add (Nat.add highRemaining lowWidth) 1)))
    (point : ClassicalAlgorithms.EllipticCurve.Point curve) (store : Store ctx)
    (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
      curve table point store) (selected : AffinePoint curve.curve) (column : Fin 5)
    (stream : Fin 2) (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
    (initial : Raw capacity)
    (represented : selected.toMathlib =
      (RuntimeTable.index (selectorCoordinates
        (selector capacity stream (Nat.add highRemaining lowWidth) bounded) initial).1
        (selectorCoordinates
          (selector capacity stream (Nat.add highRemaining lowWidth) bounded) initial).2).val •
          point) :
    let transported := MeasuredPointAddition.affineAtModulus curve sameModulus selected
    let transportedCurve := MeasuredPointAddition.curveAtModulus curve sameModulus
    letI : Fact target.Prime := ⟨transportedCurve.prime⟩
    ((Query.selectedWord stream highRemaining lowWidth bounded
      (RuntimeTable.tableValue (store.read (table.runtimeSource column))) initial).val :
        ZMod target) =
      pointFieldColumns transportedCurve transported column := by
  intro transported transportedCurve
  have actual := stored_selected_point_field_value curve table point store values column
    stream bounded initial
  have read := actual.trans (congrArg
    (fun value : ClassicalAlgorithms.EllipticCurve.Point curve =>
      ClassicalRoutines.EllipticCurve.WindowTables.pointFiveColumns curve value column)
    represented.symm)
  exact table_point_word_at_modulus curve target sameModulus selected column _ read


/-- Every actual allocated query occurrence reads that same original affine mathematical column. -/
lemma allocated_selected_affine_column_field {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum}
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (stream : Fin 2) (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
    (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (Nat.pow 2 (Nat.add (Nat.add highRemaining lowWidth) 1)))
    (feedback : Sampling.Storage.Frame ctx capacity capacity (Nat.pow 2 lowWidth))
    (curve : CurveSpec capacity) (target : Nat) (sameModulus : curve.field.modulus = target)
    (point : ClassicalAlgorithms.EllipticCurve.Point curve) (store : Store ctx)
    (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
      curve table point store) (selected : AffinePoint curve.curve) (occurrence : Fin 6)
    (initial : Raw capacity)
    (represented : selected.toMathlib =
      (RuntimeTable.index (selectorCoordinates
        (selector capacity stream (Nat.add highRemaining lowWidth) bounded) initial).1
        (selectorCoordinates
          (selector capacity stream (Nat.add highRemaining lowWidth) bounded) initial).2).val •
          point) :
    let source := Query.Sparse.Sequence.allocatedInputs same stream bounded fits table feedback
    let transported := MeasuredPointAddition.affineAtModulus curve sameModulus selected
    let transportedCurve := MeasuredPointAddition.curveAtModulus curve sameModulus
    letI : Fact target.Prime := ⟨transportedCurve.prime⟩
    ((Query.selectedWord stream highRemaining lowWidth bounded
      (RuntimeTable.storedWordTable (source.parameters occurrence) store) initial).val :
        ZMod target) =
      pointFieldColumns transportedCurve transported (QueryColumns.column occurrence) := by
  intro source transported transportedCurve
  exact selected_stored_affine_column_field curve target sameModulus table point store values
    selected (QueryColumns.column occurrence) stream bounded initial represented

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
