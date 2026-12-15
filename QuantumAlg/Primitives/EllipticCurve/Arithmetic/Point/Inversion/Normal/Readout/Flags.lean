/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Core
import all QuantumAlg.Components.Encoded.BitGates.WirePlacement.Subsystem.Gates

/-!
# The actual temporary normal-control flip on the complete physical seed

The selected N wire belongs to the original intrinsic subsystem. Flipping
it changes that same source flag and retains the full physical complement,
including all payload high bits and all separately placed EEA tail systems.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal

namespace Readout

noncomputable section

open EncodedBit BinaryLabelEncoding
open MAU.Inversion.SharedEEA.Scanned ControlledResidentWidthPlacement

private lemma normalBit_placed {small capacity : Nat} (within : small ≤ capacity) :
    (subsystem within).placeBit (encoding_total small) (encoding_total capacity)
      (Frame.normalBit small) = Frame.normalBit capacity := by
  apply eq_of_wire_eq
  exact ((subsystem within).placeBit_wire (encoding_total small) (encoding_total capacity)
    (ControlledResidentReuse.WidthPlacement.flagBit small
      (prodRightBit .bool (.prod .bool .bool) (prodLeftBit .bool .bool boolBit)))).trans
    (congrArg EncodedBit.wire (suffix_lens within
      (prodRightBit .bool (.prod .bool .bool) (prodLeftBit .bool .bool boolBit))))

private lemma normalBit_assemble {small capacity : Nat} (within : small ≤ capacity)
    (value : Frame.Raw small) (saved : Complement within) :
    (Frame.normalBit capacity).flip (assemble within value saved) =
      assemble within ((Frame.normalBit small).flip value) saved := by
  rw [← normalBit_placed within]
  change (full within).grouping.symm
    ((Frame.normalBit small).flip
      ((full within).grouping ((full within).grouping.symm (value, saved))).1,
      ((full within).grouping ((full within).grouping.symm (value, saved))).2) = _
  simp only [Equiv.apply_symm_apply]
  rfl

private lemma normalBit_complement {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) :
    complement within ((Frame.normalBit capacity).flip state) = complement within state := by
  have rebuilt : assemble within (source within state) (complement within state) = state :=
    (full within).grouping.symm_apply_apply state
  conv_lhs => rw [← rebuilt, normalBit_assemble]
  change ((full within).grouping ((full within).grouping.symm _)).2 = _
  rw [Equiv.apply_symm_apply]

/-- The whole original physical seed changes only its same actual N flag. -/
lemma seeded_normalFlip (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) :
    (Frame.normalBit capacity).flip (seeded modulus capacity within input numerator flags) =
      seeded modulus capacity within input numerator (flags.1, (!flags.2.1, flags.2.2)) := by
  unfold seeded
  rw [normalBit_assemble]
  have blankFlip : blank capacity input numerator (flags.1, (!flags.2.1, flags.2.2)) =
      (Frame.normalBit capacity).flip (blank capacity input numerator flags) := rfl
  rw [blankFlip, normalBit_complement]
  rfl

end

end Readout

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal
