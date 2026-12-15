/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Runtime.Values
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Address.Congruence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Restoration
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Loading
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Column.Input

/-! # Actual sparse numerical seed -/

/-! # One original digit and full address survive both complete coordinate updates. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

lemma actual_seeded_digit_same (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (firstX firstY secondX secondY : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (address : Address) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    Control.digitEnabled capacity stream width bounded
      (Inversion.Normal.Readout.seeded modulus capacity within firstX firstY flags, (address, 0)) =
      Control.digitEnabled capacity stream width bounded
        (Inversion.Normal.Readout.seeded modulus capacity within secondX secondY flags,
          (address, 0)) := by
  exact Call.Sparse.Division.OrdinaryInput.digit_flags capacity stream width bounded _ _
    ((Inversion.Normal.Readout.seeded_flags modulus capacity within firstX firstY flags).trans
      (Inversion.Normal.Readout.seeded_flags modulus capacity within secondX secondY flags).symm)
    (address, 0)

lemma actual_seeded_selector_coordinates_same (modulus capacity : Nat)
    (within : modulus.size ≤ capacity)
    (firstX firstY secondX secondY : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (address : Address) (stream : Fin 2) (highRemaining lowWidth : Nat)
    (bounded : highRemaining + lowWidth ≤ 15) :
    let first : Raw capacity :=
      (Inversion.Normal.Readout.seeded modulus capacity within firstX firstY flags, (address, 0))
    let second : Raw capacity :=
      (Inversion.Normal.Readout.seeded modulus capacity within secondX secondY flags, (address, 0))
    let frame := selector capacity stream (highRemaining + lowWidth) bounded
    ((frame.stack ⟨0, by omega⟩).get first,
      frame.addressLabelAt (highRemaining + lowWidth) 0 (by omega) 0 (by omega) first) =
    ((frame.stack ⟨0, by omega⟩).get second,
      frame.addressLabelAt (highRemaining + lowWidth) 0 (by omega) 0 (by omega) second) := by
  intro first second frame
  have sameFlags :=
    (Inversion.Normal.Readout.seeded_flags modulus capacity within firstX firstY flags).trans
      (Inversion.Normal.Readout.seeded_flags modulus capacity within secondX secondY flags).symm
  have top : (frame.stack ⟨0, by omega⟩).get first =
      (frame.stack ⟨0, by omega⟩).get second := by
    change (streamBit capacity stream).get first = (streamBit capacity stream).get second
    unfold streamBit
    split_ifs
    · exact congrArg (fun value : Frame.Controls => value.1) sameFlags
    · exact congrArg (fun value : Frame.Controls => value.2.2) sameFlags
  have addressed := SelectorFrame.addressLabelAt_congr frame first second
    (fun _ => rfl) (highRemaining + lowWidth) 0 (by omega) 0 (by omega)
  exact Prod.ext top addressed

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # The actual full digit remains selected through both whole coordinate updates. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

lemma original_selected_after_two (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (firstX firstY secondX secondY : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (address : Address) (stream : Fin 2) (firstWidth secondWidth : Nat)
    (firstBound : firstWidth ≤ 15) (secondBound : secondWidth ≤ 15)
    (sameWidth : secondWidth = firstWidth)
    (active : Control.digitEnabled capacity stream firstWidth firstBound
      (Inversion.Normal.Readout.seeded modulus capacity within firstX firstY flags,
        (address, 0)) = true) :
    Control.digitEnabled capacity stream secondWidth secondBound
      (Inversion.Normal.Readout.seeded modulus capacity within secondX secondY flags,
        (address, 0)) = true := by
  subst secondWidth
  exact (actual_seeded_digit_same modulus capacity within firstX firstY secondX secondY
    flags address stream firstWidth firstBound).symm.trans active

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # The actual literal coordinate labels retain the original digit selection. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit ClassicalAlgorithms.EllipticCurve
noncomputable section

lemma original_affine_selected_after_two_literal {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (curve : CurveSpec capacity) (first selectedPoint : AffinePoint curve.curve)
    (flags : Frame.Controls) (address : Address) (highRemaining lowWidth : Nat)
    (bounded : highRemaining + lowWidth ≤ 15)
    (sameWidth : physical.width = highRemaining + lowWidth) :
    let initial : Raw capacity :=
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
        physical.inversionWithin (coordinateWord curve first.x) (coordinateWord curve first.y)
        flags, (address, 0))
    Control.digitEnabled capacity physical.stream (highRemaining + lowWidth) bounded
      initial = true →
    Control.digitEnabled capacity physical.stream physical.width physical.widthBound
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
        physical.inversionWithin (coordinateWord curve (first.x - selectedPoint.x))
        (coordinateWord curve (first.y - selectedPoint.y)) flags, (address, 0)) = true := by
  intro initial active
  exact original_selected_after_two (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin (coordinateWord curve first.x) (coordinateWord curve first.y)
    (coordinateWord curve (first.x - selectedPoint.x))
    (coordinateWord curve (first.y - selectedPoint.y)) flags address physical.stream
    (highRemaining + lowWidth) physical.width bounded physical.widthBound sameWidth active

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
