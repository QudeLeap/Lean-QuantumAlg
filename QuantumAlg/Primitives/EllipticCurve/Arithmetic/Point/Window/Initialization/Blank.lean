/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.WordUpdate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber.Set
import all QuantumAlg.Components.Encoded.BitGates.StateEquality
import all QuantumAlg.Components.Encoded.BitGates.BitEquality

/-!
# The actual coordinate X layer returns the same complete blank

The two full payload values and every complementary physical read determine
its complete output. The mathematical word setters identify that output;
they are not extra executed instructions. All source padding, metadata,
original controls, address and selector-deficit positions are retained.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization

noncomputable section

open EncodedBit EncodedBit.WindowLookup

private lemma full_get {capacity : Nat} (port : WordPort) (index : Fin capacity)
    (state : Raw capacity) :
    ((resultWord (Nat.le_refl capacity) port).bit index).get state =
      (port.value state.1).val.testBit index.val :=
  (resultWord_get (Nat.le_refl capacity) port index state).trans
    (congrArg (fun value : Fin (2 ^ capacity) => value.val.testBit index.val)
      (WordPort.fieldValue_full capacity port state.1))

/-- Both mathematical setters identify the same complete output of the one parallel X layer. -/
lemma step_eq_setWords {capacity : Nat} (x y : Fin (2 ^ capacity)) (state : Raw capacity)
    (zeroX : Frame.work2 state.1 = 0) (zeroY : Frame.numerator state.1 = 0) :
    step x y state =
      resultSetConstant (resultWord (Nat.le_refl capacity) .work2) x
        (resultSetConstant (resultWord (Nat.le_refl capacity) .numerator) y state) := by
  apply state_eq_of_get_eq (encoding_surjective capacity)
  intro observed
  by_cases inX : ∃ index, ((resultWord (Nat.le_refl capacity) .work2).bit index).wire =
      observed.wire
  · obtain ⟨index, same⟩ := inX
    rw [← eq_of_wire_eq ((resultWord (Nat.le_refl capacity) .work2).bit index) observed same]
    have loaded : ((resultWord (Nat.le_refl capacity) .work2).bit index).get
        (step x y state) = x.val.testBit index.val := by
      have actual := step_x_bit x y state index
      rw [full_get]
      change (Frame.work2 (step x y state).1).val.testBit index.val = _
      simpa only [zeroX, Fin.val_zero, Nat.zero_testBit, Bool.false_xor] using actual
    exact loaded.trans (resultSetConstant_get (resultWord (Nat.le_refl capacity) .work2)
      (resultWord_distinct (Nat.le_refl capacity) .work2) x
      (resultSetConstant (resultWord (Nat.le_refl capacity) .numerator) y state) index).symm
  · have outsideX : ∀ index,
        ((resultWord (Nat.le_refl capacity) .work2).bit index).wire ≠ observed.wire :=
      fun index same => inX ⟨index, same⟩
    by_cases inY : ∃ index,
        ((resultWord (Nat.le_refl capacity) .numerator).bit index).wire = observed.wire
    · obtain ⟨index, same⟩ := inY
      rw [← eq_of_wire_eq ((resultWord (Nat.le_refl capacity) .numerator).bit index) observed same]
      have loaded : ((resultWord (Nat.le_refl capacity) .numerator).bit index).get
          (step x y state) = y.val.testBit index.val := by
        have actual := step_y_bit x y state index
        rw [full_get]
        change (Frame.numerator (step x y state).1).val.testBit index.val = _
        simpa only [zeroY, Fin.val_zero, Nat.zero_testBit, Bool.false_xor] using actual
      have final := (resultSetConstant_observed (resultWord (Nat.le_refl capacity) .work2) x
        ((resultWord (Nat.le_refl capacity) .numerator).bit index)
        (fun other => words_separate capacity other index)
        (resultSetConstant (resultWord (Nat.le_refl capacity) .numerator) y state)).trans
          (resultSetConstant_get (resultWord (Nat.le_refl capacity) .numerator)
            (resultWord_distinct (Nat.le_refl capacity) .numerator) y state index)
      exact loaded.trans final.symm
    · have outsideY : ∀ index,
          ((resultWord (Nat.le_refl capacity) .numerator).bit index).wire ≠ observed.wire :=
        fun index same => inY ⟨index, same⟩
      have final := (resultSetConstant_observed (resultWord (Nat.le_refl capacity) .work2) x
        observed outsideX
        (resultSetConstant (resultWord (Nat.le_refl capacity) .numerator) y state)).trans
          (resultSetConstant_observed (resultWord (Nat.le_refl capacity) .numerator) y
            observed outsideY state)
      exact (step_other x y state observed outsideX outsideY).trans final.symm

private lemma blank_setNumerator {capacity : Nat} (x old y : Fin (2 ^ capacity))
    (flags : Frame.Controls) :
    resultSetConstant (Inversion.Normal.Readout.payloadWord capacity .numerator) y
        (Inversion.Normal.Readout.blank capacity x old flags) =
      Inversion.Normal.Readout.blank capacity x y flags :=
  (Inversion.Normal.Readout.setY_shape _ y).trans rfl

/-- The real affine layer loads arbitrary full X/Y into the same complete zero-coordinate blank. -/
lemma step_blank {capacity : Nat} (x y : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (suffix : Address × Extra capacity) :
    step x y (Inversion.Normal.Readout.blank capacity 0 0 flags, suffix) =
      (Inversion.Normal.Readout.blank capacity x y flags, suffix) := by
  have actual := step_eq_setWords x y
    (Inversion.Normal.Readout.blank capacity 0 0 flags, suffix)
    (Inversion.Normal.Readout.blank_work2 capacity 0 0 flags) rfl
  have first := Inversion.Normal.Readout.window_setWord .numerator y
    (Inversion.Normal.Readout.blank capacity 0 0 flags) suffix
  have firstBlank := first.trans
    (congrArg (fun value : Frame.Raw capacity => (value, suffix))
      (blank_setNumerator 0 0 y flags))
  have second := (Inversion.Normal.Readout.window_setWord .work2 x
    (Inversion.Normal.Readout.blank capacity 0 y flags) suffix).trans
      (congrArg (fun value : Frame.Raw capacity => (value, suffix))
        (Inversion.Normal.Readout.blank_setX 0 x y flags))
  exact actual.trans
    ((congrArg (resultSetConstant (resultWord (Nat.le_refl capacity) .work2) x) firstBlank).trans
      second)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization
