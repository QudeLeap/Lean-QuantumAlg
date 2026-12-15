/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber.Set

/-!
# Intrinsic denominator reads after a complete physical word update

The original full-capacity Work2 setter supplies every intrinsic payload
bit. Its three physical tail positions remain unchanged, including when
the intrinsic width is smaller than the physical capacity. These are label
identities for the actual setter used in the query output equation.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call

noncomputable section

open EncodedBit EncodedBit.WindowLookup
open MAU.Inversion.SharedEEA.Scanned.ControlledResidentWidthPlacement

/-- Every intrinsic payload bit reads the corresponding bit of the complete updated Work2. -/
lemma source_work2_set_payload {small capacity : Nat} (within : small ≤ capacity)
    (value : Fin (2 ^ capacity)) (state : Frame.Raw capacity) (index : Fin small) :
    (Readout.source within (resultSetConstant
      (⟨WordPort.work2.bit capacity⟩ : Word (Frame.encoding capacity) capacity)
      value state)).1.1.1.secondWord.getMsbD index.val = value.val.testBit index.val := by
  rw [Readout.secondWord_source_get within ⟨index.val, by omega⟩]
  let physical : Fin capacity := ⟨index.val, lt_of_lt_of_le index.isLt within⟩
  have position : extendedWord within ⟨index.val, by omega⟩ =
      (⟨physical.val, by have bound := physical.isLt; omega⟩ : Fin (capacity + 3)) :=
    Fin.ext (extendedWord_payload within index)
  rw [position]
  exact resultSetConstant_get
    (⟨WordPort.work2.bit capacity⟩ : Word (Frame.encoding capacity) capacity)
    (WordPort.bit_index_injective capacity .work2) value state physical

/-- Updating the full payload preserves all three separate intrinsic Work2 tail systems. -/
lemma source_work2_set_padding {small capacity : Nat} (within : small ≤ capacity)
    (value : Fin (2 ^ capacity)) (state : Frame.Raw capacity) (index : Fin 3) :
    (Readout.source within (resultSetConstant
      (⟨WordPort.work2.bit capacity⟩ : Word (Frame.encoding capacity) capacity)
      value state)).1.1.1.secondWord.getMsbD (small + index.val) =
      (Readout.source within state).1.1.1.secondWord.getMsbD (small + index.val) := by
  rw [Readout.secondWord_source_get within ⟨small + index.val, by omega⟩,
    Readout.secondWord_source_get within ⟨small + index.val, by omega⟩]
  apply resultSetConstant_observed
  intro payload same
  have positions := congrArg Fin.val same
  change capacity + 3 + payload.val = capacity + 3 +
    (extendedWord within ⟨small + index.val, by omega⟩).val at positions
  rw [extendedWord_padding within index] at positions
  have bound := payload.isLt
  omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call
