/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Density
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Normal.Label

/-!
# Independent complete word results of the normal multiplication stage

The result is computed only from the original X/Y, original selectors and
the actual digit. It retains the complete seed metadata, high capacity,
address and suffix. No execution operator or returned-state projection is
used to define the expected product or its selected N sector.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section

open EncodedBit EncodedBit.WindowLookup

/-- The numerical Call target changes only Y at N=true, on arbitrary complete original words. -/
lemma sparse_multiplication_seeded_result_label
    (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (fits : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (tail : Window.Address × Window.Extra capacity) :
    numericalLabel params within
        (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
          fits input numerator flags, tail) =
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity fits input
        (if flags.2.1 then product params within input numerator else numerator) flags, tail) := by
  have normal : (Frame.normalBit capacity).get
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
        fits input numerator flags) = flags.2.1 :=
    congrArg (fun controls : Frame.Controls => controls.2.1)
      (Inversion.Normal.Readout.seeded_flags (Arithmetic.Sparse.modulus params) capacity
        fits input numerator flags)
  have fullX : Frame.work2
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
        fits input numerator flags) = input :=
    Inversion.Normal.Readout.seeded_work2 (Arithmetic.Sparse.modulus params) capacity
      fits input numerator flags
  have fullY : Frame.numerator
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
        fits input numerator flags) = numerator :=
    Inversion.Normal.Readout.seeded_numerator (Arithmetic.Sparse.modulus params) capacity
      fits input numerator flags
  unfold numericalLabel
  rw [normal]
  split_ifs
  · rw [fullX, fullY, Inversion.Normal.Readout.seeded_window_setNumerator]
  · rfl

/-- The actual toggle and Call target retain the seed at the independently selected product. -/
lemma sparse_multiplication_normal_result_label
    (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (fits : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (control work : Bool) (address : Window.Address)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    let selected := Window.Control.digitEnabled capacity stream width bounded
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity fits input
        numerator (control, (false, work)), (address, 0)) && !decide (input = 0)
    numericalLabel params within
        (Chain.Normal.step capacity
          (Window.Enable.step capacity stream width bounded
            (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
              fits input numerator (control, (false, work)), (address, 0)))) =
      Window.Enable.step capacity stream width bounded
        (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity fits input
          (if selected then product params within input numerator else numerator)
          (control, (selected, work)), (address, 0)) := by
  intro selected
  rw [Window.Normal.step_enabled_seed, Bool.false_xor,
    numericalLabel_enable params within (Phase.Enable.capacity_pos params within),
    sparse_multiplication_seeded_result_label]

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
