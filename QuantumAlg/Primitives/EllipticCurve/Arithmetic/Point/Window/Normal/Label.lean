/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Normal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Flags
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Pool
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded.Input

/-!
# The genuine normal toggle on the complete enabled seed

The existing native program toggles the original N by the live digit enable
and the complete X word's nonzero test. Both original N and borrowed work W
are arbitrary. Every other physical coordinate is retained, including the
original seed, complete address and selector deficit.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Normal

noncomputable section

open EncodedBit

private lemma enable_work2 (capacity : Nat) (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (state : Raw capacity) :
    Frame.work2 (Enable.step capacity stream width bounded state).1 =
      Frame.work2 state.1 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have reads := Enable.step_other capacity stream width bounded
    ((resultWord (Nat.le_refl capacity) .work2).bit index)
    (Chain.Normal.flag_sources capacity index) state
  simpa only [resultWord_get, WordPort.fieldValue_full, WordPort.value] using reads

private lemma normal_flip_seed (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (tail : Address × Extra capacity) :
    (Control.normalBit capacity).flip
        (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags, tail) =
      (Inversion.Normal.Readout.seeded modulus capacity within input numerator
        (flags.1, (!flags.2.1, flags.2.2)), tail) := by
  change ((Frame.normalBit capacity).flip _, tail) = _
  rw [Inversion.Normal.Readout.seeded_normalFlip]

/-- The actual live flag and the full-capacity X word determine selection. -/
lemma selected_enabled_seed (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    Chain.Normal.selected capacity
        (Enable.step capacity stream width bounded
          (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags,
            (address, 0))) =
      (Control.digitEnabled capacity stream width bounded
        (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags,
          (address, 0)) && !decide (input = 0)) := by
  rw [Chain.Normal.selected_value]
  have clean : (Enable.outputBit capacity).get
      (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags,
        (address, 0)) = false :=
    Enable.outputBit_clean capacity _
      ⟨Inversion.Normal.Readout.seeded_cleanPool modulus capacity within input numerator flags,
        rfl⟩
  rw [Enable.step_output_of_zero capacity stream width bounded _ clean, enable_work2,
    Inversion.Normal.Readout.seeded_work2]
  rfl

/-- Only the original N flag changes; both N sectors and all binary X/Y are admitted. -/
lemma step_enabled_seed (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    Chain.Normal.step capacity
        (Enable.step capacity stream width bounded
          (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags,
            (address, 0))) =
      Enable.step capacity stream width bounded
        (Inversion.Normal.Readout.seeded modulus capacity within input numerator
          (flags.1, (flags.2.1 ^^
            (Control.digitEnabled capacity stream width bounded
              (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags,
                (address, 0)) && !decide (input = 0)), flags.2.2)), (address, 0)) := by
  change (if Chain.Normal.selected capacity _ then (Control.normalBit capacity).flip _
    else _) = _
  rw [selected_enabled_seed]
  cases active : (Control.digitEnabled capacity stream width bounded
      (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags,
        (address, 0)) && !decide (input = 0)) with
  | false =>
    rw [ite_eq_right Bool.false_ne_true, Bool.xor_false]
  | true =>
    rw [ite_eq_left rfl, Bool.xor_true]
    exact (Control.toggle_normal_comm capacity stream width bounded _).symm.trans
      (congrArg (Enable.step capacity stream width bounded)
        (normal_flip_seed modulus capacity within input numerator flags (address, 0)))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Normal
