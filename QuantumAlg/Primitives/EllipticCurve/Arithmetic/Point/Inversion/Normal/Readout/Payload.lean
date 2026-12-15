/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Unlookup
import all QuantumAlg.Components.Encoded.BitGates.Word.ConstantXor
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber.Set

/-! # Updating a window word preserves its external address and suffix -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal

namespace Readout

noncomputable section

open EncodedBit EncodedBit.WindowLookup

private def payloadWord (capacity : Nat) (port : WordPort) :
    EncodedBit.Word (Frame.encoding capacity) capacity := ⟨port.bit capacity⟩

private lemma window_xorWord {capacity : Nat} (port : WordPort) (value : Fin (2 ^ capacity))
    (state : Frame.Raw capacity)
    (suffix : Fin (2 ^ 15) × Fin (2 ^ Window.extraWidth capacity)) :
    Word.xorConstantStep (Window.resultWord (Nat.le_refl capacity) port) value (state, suffix) =
      (Word.xorConstantStep (payloadWord capacity port) value state, suffix) := by
  rw [Word.xorConstantStep_eq_indicesStep, Word.xorConstantStep_eq_indicesStep]
  have retained (indices : List (Fin capacity)) (state : Frame.Raw capacity) :
      Word.xorConstantIndicesStep (Window.resultWord (Nat.le_refl capacity) port) indices
          (state, suffix) =
        (Word.xorConstantIndicesStep (payloadWord capacity port) indices state, suffix) := by
    induction indices generalizing state with
    | nil => rfl
    | cons index rest ih => exact ih (((payloadWord capacity port).bit index).flip state)
  exact retained _ state

/-- The actual window word setter preserves its whole external suffix. -/
lemma window_setWord {capacity : Nat} (port : WordPort) (value : Fin (2 ^ capacity))
    (state : Frame.Raw capacity)
    (suffix : Fin (2 ^ 15) × Fin (2 ^ Window.extraWidth capacity)) :
    resultSetConstant (Window.resultWord (Nat.le_refl capacity) port) value (state, suffix) =
      (resultSetConstant (payloadWord capacity port) value state, suffix) := by
  unfold resultSetConstant
  exact window_xorWord port _ state suffix

end

end Readout

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal
