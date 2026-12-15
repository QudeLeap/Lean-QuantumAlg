/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Flags

/-!
# All original retained C/N/W flags at the actual seed boundary

Every existing flag lens commutes with the same intrinsic/capacity assembly.
The full source, unused complement and numerical high words remain present.
The seed changes only the selected retained flag, with no arithmetic-domain
or execution-action premise.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace Inversion.Normal.Readout

noncomputable section
open QuantumAlg EncodedBit BinaryLabelEncoding
open MAU.Inversion.SharedEEA.Scanned ControlledResidentWidthPlacement

private lemma retainedFlag_placed {small capacity : Nat} (within : small ≤ capacity)
    (bit : EncodedBit ControlledResidentFrame.flagsEncoding) :
    (subsystem within).placeBit (encoding_total small) (encoding_total capacity)
      (ControlledResidentReuse.WidthPlacement.flagBit small bit) =
      ControlledResidentReuse.WidthPlacement.flagBit capacity bit := by
  apply eq_of_wire_eq
  exact ((subsystem within).placeBit_wire (encoding_total small) (encoding_total capacity)
    (ControlledResidentReuse.WidthPlacement.flagBit small bit)).trans
      (congrArg EncodedBit.wire (suffix_lens within bit))

private lemma retainedFlag_assemble {small capacity : Nat} (within : small ≤ capacity)
    (bit : EncodedBit ControlledResidentFrame.flagsEncoding)
    (value : Frame.Raw small) (saved : Complement within) :
    (ControlledResidentReuse.WidthPlacement.flagBit capacity bit).flip
        (assemble within value saved) =
      assemble within ((ControlledResidentReuse.WidthPlacement.flagBit small bit).flip value)
        saved := by
  rw [← retainedFlag_placed within bit]
  change (full within).grouping.symm
    ((ControlledResidentReuse.WidthPlacement.flagBit small bit).flip
      ((full within).grouping ((full within).grouping.symm (value, saved))).1,
      ((full within).grouping ((full within).grouping.symm (value, saved))).2) = _
  simp only [Equiv.apply_symm_apply]
  rfl

private lemma retainedFlag_complement {small capacity : Nat} (within : small ≤ capacity)
    (bit : EncodedBit ControlledResidentFrame.flagsEncoding) (state : Frame.Raw capacity) :
    complement within ((ControlledResidentReuse.WidthPlacement.flagBit capacity bit).flip state) =
      complement within state := by
  have rebuilt : assemble within (source within state) (complement within state) = state :=
    (full within).grouping.symm_apply_apply state
  conv_lhs => rw [← rebuilt, retainedFlag_assemble]
  change ((full within).grouping ((full within).grouping.symm _)).2 = _
  rw [Equiv.apply_symm_apply]

/-- Every original retained flag lens acts only on its corresponding actual seed flag. -/
lemma seeded_retainedFlag_flip (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (bit : EncodedBit ControlledResidentFrame.flagsEncoding) :
    (ControlledResidentReuse.WidthPlacement.flagBit capacity bit).flip
        (seeded modulus capacity within input numerator flags) =
      seeded modulus capacity within input numerator (bit.flip flags) := by
  unfold seeded
  rw [retainedFlag_assemble]
  have blankFlip : blank capacity input numerator (bit.flip flags) =
      (ControlledResidentReuse.WidthPlacement.flagBit capacity bit).flip
        (blank capacity input numerator flags) := rfl
  rw [blankFlip, retainedFlag_complement]
  rfl

end
end Inversion.Normal.Readout
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
