/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.WordUpdate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Coordinates.Bounds
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Stages
import all QuantumAlg.Util.ResidueEncoding.Value

/-! # Horizontal difference from the first paid table column -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit.WindowLookup
open ClassicalAlgorithms.EllipticCurve (CurveSpec coordinateWord)
noncomputable section

/-- The complete original coordinate difference, computed in the same curve field. -/
private def firstDifferenceWord {capacity : Nat} (curve : CurveSpec capacity)
    (first selectedPoint : AffinePoint curve.curve) : Fin (2 ^ capacity) :=
  coordinateWord curve (first.x - selectedPoint.x)

lemma original_first_body_difference (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity) (curve : CurveSpec capacity)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (2 ^ (highRemaining + lowWidth + 1)))
    (point : ClassicalAlgorithms.EllipticCurve.Point curve) (store : Store ctx)
    (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
      curve table point store)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (first selectedPoint : AffinePoint curve.curve) (flags : Frame.Controls) (address : Address) :
    let initial : Raw capacity :=
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        (coordinateWord curve first.x) (coordinateWord curve first.y) flags address)
    let lookup := selector capacity stream (highRemaining + lowWidth) bounded
    let top := (selectorCoordinates lookup initial).1
    let row := (selectorCoordinates lookup initial).2
    selectedPoint.toMathlib = (RuntimeTable.index top row).val • point →
    Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial = true →
    Frame.work2 (queryStages params within stream highRemaining lowWidth bounded fits
      (runtimeWordTable (capacity := capacity)
        (width := highRemaining + lowWidth) (table.runtimeSource 0) store) 0 initial).2.1.1 =
          firstDifferenceWord curve first selectedPoint := by
  intro initial lookup top row represented active
  let wordTable :=
    runtimeWordTable (capacity := capacity) (width := highRemaining + lowWidth)
      (table.runtimeSource 0) store
  have canonical : ∀ top row, (wordTable top row).val < Arithmetic.Sparse.modulus params := by
    intro top row
    exact (table.runtimeTableValue_canonical curve point store values 0 top row).trans_eq
      sameModulus.symm
  have inputBound := Query.Sparse.Coordinates.coordinate_bound
    params curve sameModulus first.x
  have numeratorBound := Query.Sparse.Coordinates.coordinate_bound
    params curve sameModulus first.y
  have numeric := seeded_query_target_numeric params within stream highRemaining lowWidth bounded
    fits wordTable canonical seedWithin (coordinateWord curve first.x)
      (coordinateWord curve first.y) flags address inputBound
      numeratorBound 0 (by decide) active
  have initialX := Inversion.Normal.Readout.seeded_work2 (Arithmetic.Sparse.modulus params)
    capacity seedWithin (coordinateWord curve first.x) (coordinateWord curve first.y) flags
  have stored := original_stored_horizontal_difference curve table point store values
    top row first selectedPoint represented
  exact fin_add_mod_value_chain numeric initialX sameModulus stored

private lemma seededFirstUpdate (modulus capacity : Nat)
    (within : modulus.size ≤ capacity) (previous y actual target : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address) (numeric : actual = target) :
    resultSetConstant (resultWord (Nat.le_refl capacity) .work2) actual
        (seededQueryRaw modulus capacity within previous y flags address) =
      seededQueryRaw modulus capacity within target y flags address := by
  subst actual
  let suffix : Address × Extra capacity := (address, 0)
  exact Inversion.Normal.Readout.seeded_window_setWork2 modulus capacity within
    previous y flags target suffix

lemma original_first_result_raw (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (2 ^ (highRemaining + lowWidth + 1)))
    (feedback : Sampling.Storage.Frame ctx capacity capacity (2 ^ lowWidth))
    (curve : CurveSpec capacity) (sameModulus : Arithmetic.Sparse.modulus params =
      curve.field.modulus) (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    (store : Store ctx)
    (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
      curve table point store)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (first selectedPoint : AffinePoint curve.curve) (flags : Frame.Controls) (address : Address) :
    let initial : Raw capacity :=
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        (coordinateWord curve first.x) (coordinateWord curve first.y) flags address)
    let lookup := selector capacity stream (highRemaining + lowWidth) bounded
    let top := (selectorCoordinates lookup initial).1
    let row := (selectorCoordinates lookup initial).2
    selectedPoint.toMathlib = (RuntimeTable.index top row).val • point →
    Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial = true →
    resultSetConstant (resultWord (Nat.le_refl capacity) .work2)
      (Frame.work2 (queryStages params within stream highRemaining lowWidth bounded fits
      (runtimeWordTable (capacity := capacity)
        (width := highRemaining + lowWidth)
        ((Query.Sparse.Sequence.allocatedInputs same stream bounded fits
            table feedback).parameters 0).source store) 0 initial).2.1.1) initial =
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        (firstDifferenceWord curve first selectedPoint) (coordinateWord curve first.y)
          flags address) := by
  intro initial lookup top row represented active
  have numeric := original_first_body_difference params within stream highRemaining lowWidth
    bounded fits curve sameModulus table point store values seedWithin first selectedPoint
    flags address represented active
  exact seededFirstUpdate (Arithmetic.Sparse.modulus params) capacity seedWithin
    (coordinateWord curve first.x) (coordinateWord curve first.y) _
    (firstDifferenceWord curve first selectedPoint) flags address numeric

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
