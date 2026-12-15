/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Word.FirstOne.ManyDirty.Polynomial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Length.Encoder.Program
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Length.Encoder.Height

/-! # Polynomial resources for actual original-word terminal length encoding -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.LengthEncoder

noncomputable section
open EncodedBit LengthCoordinates NumberTheory.SharedEEA

def encoderBound (width : Nat) : Nat :=
  (width + 1) + 12 * (width + 3) * (width + 1) + 4 * (width + 3) +
    (width + 1) * (width + 3)

private lemma actual_envelope (width : Nat) :
    ScanMetadata.addressWidth width + 12 * (width + 3) * height width + 4 * (width + 3) +
      ScanMetadata.addressWidth width * (width + 3) ≤ encoderBound width := by
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  have address : ScanMetadata.addressWidth width ≤ width + 1 := by
    change width.size + 1 ≤ width + 1; omega
  have treeHeight := (height_fits width).trans address
  have volume := Nat.mul_le_mul_left (12 * (width + 3)) treeHeight
  have output := Nat.mul_le_mul_right (width + 3) address
  unfold encoderBound
  omega

lemma actual_encoder_card (width : Nat) (field : Field) (first : Bool)
    (capacity : width + 3 ≤ 2 ^ ScanMetadata.addressWidth width) :
    (program width field first (height width) (height_capacity width capacity)
      (height_fits width)).eventCost.card ≤ encoderBound width := by
  exact ((bank width field first).encoder_card_bound (height width)
    (height_capacity width capacity) (height_fits width)).trans (actual_envelope width)

lemma actual_encoder_time (width : Nat) (field : Field) (first : Bool)
    (capacity : width + 3 ≤ 2 ^ ScanMetadata.addressWidth width) :
    (program width field first (height width) (height_capacity width capacity)
      (height_fits width)).evaluatedEventDepth Resource.Event.quantumDuration ≤
        encoderBound width := by
  exact ((bank width field first).encoder_time_bound (height width)
    (height_capacity width capacity) (height_fits width)).trans (actual_envelope width)

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.LengthEncoder
