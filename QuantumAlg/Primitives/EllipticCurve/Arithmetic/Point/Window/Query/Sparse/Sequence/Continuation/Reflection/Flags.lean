/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.Label
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Exceptional.Value
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Product

/-!
# The actual independent multiplication and exceptional-query outputs clear N

The digit reads only the original control/work bits and address. Changing
the numerical words or N does not change that digit. The same actual
normal selector is therefore toggled twice in this finite output flow.
No execution or cleanliness certificate is an input to this calculation.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

private lemma digit_from_control_work {capacity : Nat}
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (first second : Frame.Raw capacity) (address : Address)
    (control : first.2.1 = second.2.1) (work : first.2.2.2 = second.2.2.2) :
    Control.digitEnabled capacity stream width bounded (first, (address, 0)) =
      Control.digitEnabled capacity stream width bounded (second, (address, 0)) := by
  have readings : ∀ index : Fin (width + 1),
      (digitBit capacity stream width bounded index).get (first, (address, 0)) =
        (digitBit capacity stream width bounded index).get (second, (address, 0)) := by
    intro index
    refine Fin.cases ?_ (fun _ => ?_) index
    · change (streamBit capacity stream).get _ = (streamBit capacity stream).get _
      unfold streamBit
      split_ifs
      · exact control
      · exact work
    · rfl
  unfold Control.digitEnabled
  simp_rw [readings]

private lemma seeded_digit_from_control_work (modulus capacity : Nat)
    (within : modulus.size ≤ capacity) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (firstInput firstNumerator secondInput secondNumerator : Fin (2 ^ capacity))
    (firstFlags secondFlags : Frame.Controls) (address : Address)
    (control : firstFlags.1 = secondFlags.1) (work : firstFlags.2.2 = secondFlags.2.2) :
    Control.digitEnabled capacity stream width bounded
        (seededQueryRaw modulus capacity within firstInput firstNumerator firstFlags address) =
      Control.digitEnabled capacity stream width bounded
        (seededQueryRaw modulus capacity within
          secondInput secondNumerator secondFlags address) := by
  have first := Inversion.Normal.Readout.seeded_flags modulus capacity within
    firstInput firstNumerator firstFlags
  have second := Inversion.Normal.Readout.seeded_flags modulus capacity within
    secondInput secondNumerator secondFlags
  exact digit_from_control_work stream width bounded _ _ address
    ((congrArg (fun flags : Frame.Controls => flags.1) first).trans
      (control.trans (congrArg (fun flags : Frame.Controls => flags.1) second).symm))
    ((congrArg (fun flags : Frame.Controls => flags.2.2) first).trans
      (work.trans (congrArg (fun flags : Frame.Controls => flags.2.2) second).symm))

/-- Replacing the numerator and stored N preserves the same original digit selector. -/
private lemma finite_normal_cleanup (modulus capacity : Nat)
    (within : modulus.size ≤ capacity) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (input before after : Fin (2 ^ capacity))
    (firstFlags secondFlags : Frame.Controls) (address : Address)
    (sameControl : firstFlags.1 = secondFlags.1)
    (sameWork : firstFlags.2.2 = secondFlags.2.2) (normal : Bool)
    (initial : normal =
      (Control.digitEnabled capacity stream width bounded
        (seededQueryRaw modulus capacity within input before secondFlags address) &&
          !decide (input = 0))) :
    (normal ^^ (Control.digitEnabled capacity stream width bounded
      (seededQueryRaw modulus capacity within input after firstFlags address) &&
        !decide (input = 0))) = false := by
  have digit := seeded_digit_from_control_work modulus capacity within stream width bounded
    input after input before firstFlags secondFlags address sameControl sameWork
  have selected := congrArg (fun value : Bool => value && !decide (input = 0)) digit
  exact (congrArg (fun value : Bool => normal ^^ value) (selected.trans initial.symm)).trans
    (Bool.xor_self normal)

/-- The actual finite output flow clears the same original normal bit without a caller premise. -/
lemma multiplication_exceptional_reflection_normal_zero
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    (store : Store ctx) (data : CanonicalInput params capacity)
    (table : Bool → Fin (2 ^ (source.highRemaining + source.lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top row, (table top row).val < Arithmetic.Sparse.modulus params) :
    reflectionOutputNormal physical
      (exceptionalOutputInput params physical.within source.stream source.highRemaining
        source.lowWidth source.bounded source.fits table canonical
        (thirdMultiplicationOutput physical source store data)) = false := by
  let numbers := thirdMultiplicationNumbers physical source store data
  have normal := thirdMultiplicationNumbers_normal_eq physical source store data
  have actual := finite_normal_cleanup (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin physical.stream physical.width physical.widthBound
    numbers.x data.numerator
    (exceptionalOutputWord params physical.within source.stream source.highRemaining
      source.lowWidth source.bounded source.fits table
      (thirdMultiplicationOutput physical source store data))
    (data.control, (numbers.normal, data.work)) (data.control, (false, data.work)) data.address
    rfl rfl numbers.normal normal
  exact actual

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
