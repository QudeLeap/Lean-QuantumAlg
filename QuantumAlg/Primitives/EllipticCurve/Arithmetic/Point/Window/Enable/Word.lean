/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Control.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.WordUpdate

/-!
# Complete payload words outside the actual enable output

The whole-digit toggle preserves every bit of any disjoint payload port.
The statement also covers zero capacity without a new geometry restriction.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Enable

noncomputable section

/-- A complete payload word is retained when every bit is outside the enable output. -/
lemma step_word_of_disjoint (capacity : Nat) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (port : WordPort)
    (outside : ∀ index : Fin capacity, (outputBit capacity).wire ≠
      (Window.pointBit capacity (port.bit capacity index)).wire)
    (state : Window.Raw capacity) :
    port.value (step capacity stream width bounded state).1 = port.value state.1 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have actual := step_other capacity stream width bounded
    (Window.pointBit capacity (port.bit capacity index)) (outside index) state
  exact (WordPort.bit_get capacity port index _).symm.trans
    (actual.trans (WordPort.bit_get capacity port index _))

/-- The fixed enable output is disjoint from every complete physical payload port. -/
lemma step_full_payload_word (capacity : Nat) (positive : Nat.lt Nat.zero capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (port : WordPort)
    (state : Window.Raw capacity) :
    port.value (step capacity stream width bounded state).1 = port.value state.1 := by
  exact step_word_of_disjoint capacity stream width bounded port
    (Window.Control.enable_payload_ne capacity positive port) state

/-- Actual enable commutes with the full X update of the same original seeded window. -/
lemma step_seeded_set_work2 (modulus capacity : Nat) (positive : Nat.lt Nat.zero capacity)
    (within : Nat.le (Nat.size modulus) capacity)
    (input numerator : Fin (Nat.pow (Nat.succ (Nat.succ Nat.zero)) capacity))
    (flags : Frame.Controls)
    (suffix : Window.Address × Window.Extra capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (value : Fin (Nat.pow (Nat.succ (Nat.succ Nat.zero)) capacity)) :
    EncodedBit.WindowLookup.resultSetConstant
      (Window.resultWord (Nat.le_refl capacity) .work2) value
        (step capacity stream width bounded
          (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags,
            suffix)) =
      step capacity stream width bounded
        (Inversion.Normal.Readout.seeded modulus capacity within value numerator flags,
          suffix) := by
  have moved := Window.Control.toggle_set_payload capacity positive .work2
    stream width bounded value
    (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags, suffix)
  have updated := Inversion.Normal.Readout.seeded_window_setWork2 modulus capacity within
    input numerator flags value suffix
  exact moved.symm.trans (congrArg (step capacity stream width bounded) updated)


end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Enable
