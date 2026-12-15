/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement.Coordinates
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement.Carrier

/-! # Full work-word, numerator and C/N/W coordinates of the actual width injection -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentWidthPlacement

noncomputable section

open QuantumAlg.EncodedBit
open BinaryLabelEncoding

private def registerWire (capacity : Nat) (wire : Fin (SharedEEA.encoding capacity).width) :
    Fin (ControlledResidentFrame.encoding capacity).width :=
  Fin.castAdd (1 + (1 + 1))
    (Fin.castAdd capacity (Fin.castAdd (poolEncoding capacity).width wire))

private lemma registerBit_wire (capacity : Nat) (bit : EncodedBit (SharedEEA.encoding capacity)) :
    (ControlledResidentReuse.WidthPlacement.registerBit capacity bit).wire =
      registerWire capacity bit.wire := rfl

/-- Every selected physical first-word position maps before any intrinsic reuse is interpreted. -/
lemma firstWord_wire {small large : Nat} (within : small ≤ large) (index : Fin (small + 3)) :
    frameWires within
        (ControlledResidentReuse.WidthPlacement.registerBit small
          (SharedEEA.firstWordBit small index)).wire =
      (ControlledResidentReuse.WidthPlacement.registerBit large
        (SharedEEA.firstWordBit large (extendedWord within index))).wire := by
  rw [registerBit_wire, registerBit_wire]
  change frameWires within
      (Fin.castAdd (1 + (1 + 1))
        (Fin.castAdd small (Fin.castAdd (poolEncoding small).width
          (Fin.castAdd
            ((small.size + small.size + (small.size + small.size)) + (1 + 1 + (1 + 1) + 1))
            (Fin.castAdd (small + 3) index))))) = _
  unfold frameWires
  repeat' erw [append_left]
  all_goals rfl

/-- The entire second word, including its three tail positions, uses its carrier word offset. -/
lemma secondWord_wire {small large : Nat} (within : small ≤ large) (index : Fin (small + 3)) :
    frameWires within
        (ControlledResidentReuse.WidthPlacement.registerBit small
          (SharedEEA.secondWordBit small index)).wire =
      (ControlledResidentReuse.WidthPlacement.registerBit large
        (SharedEEA.secondWordBit large (extendedWord within index))).wire := by
  rw [registerBit_wire, registerBit_wire]
  change frameWires within
      (Fin.castAdd (1 + (1 + 1))
        (Fin.castAdd small (Fin.castAdd (poolEncoding small).width
          (Fin.castAdd
            ((small.size + small.size + (small.size + small.size)) + (1 + 1 + (1 + 1) + 1))
            (Fin.natAdd (small + 3) index))))) = _
  unfold frameWires
  repeat' first
    | erw [append_left]
    | erw [append_right]
  all_goals rfl

lemma firstWord_lens {small large : Nat} (within : small ≤ large) (index : Fin (small + 3)) :
    carrierBit within
        (ControlledResidentReuse.WidthPlacement.registerBit small
          (SharedEEA.firstWordBit small index)) =
      ControlledResidentReuse.WidthPlacement.registerBit large
        (SharedEEA.firstWordBit large (extendedWord within index)) :=
  carrierBit_eq within _ _ (firstWord_wire within index)

lemma secondWord_lens {small large : Nat} (within : small ≤ large) (index : Fin (small + 3)) :
    carrierBit within
        (ControlledResidentReuse.WidthPlacement.registerBit small
          (SharedEEA.secondWordBit small index)) =
      ControlledResidentReuse.WidthPlacement.registerBit large
        (SharedEEA.secondWordBit large (extendedWord within index)) :=
  carrierBit_eq within _ _ (secondWord_wire within index)


private lemma append_identity (left right : Nat) :
    append (Function.Embedding.refl (Fin left)) (Function.Embedding.refl (Fin right)) =
      Function.Embedding.refl (Fin (left + right)) := by
  apply Function.Embedding.ext
  intro index
  change finSumFinEquiv
    (Sum.map (fun value => value) (fun value => value) (finSumFinEquiv.symm index)) = index
  have same : Sum.map (fun value : Fin left => value) (fun value : Fin right => value) = id := by
    funext value
    cases value <;> rfl
  rw [same]
  exact finSumFinEquiv.apply_symm_apply index

/-- The same actual C/N/W lens is retained across every legal capacity change. -/
lemma suffix_lens {small large : Nat} (within : small ≤ large)
    (bit : EncodedBit ControlledResidentFrame.flagsEncoding) :
    carrierBit within (ControlledResidentReuse.WidthPlacement.flagBit small bit) =
      ControlledResidentReuse.WidthPlacement.flagBit large bit := by
  apply carrierBit_eq
  change frameWires within
    (Fin.natAdd (OutputCopy.encoding small).width bit.wire) = _
  unfold frameWires
  erw [append_right]
  simp only [append_identity]
  all_goals rfl

/-- Each intrinsic numerical Y bit reads that same numerical bit of the full physical numerator. -/
lemma numerator_littleEndian_lens {small large : Nat} (within : small ≤ large)
    (index : Fin small) :
    carrierBit within
        (ControlledResidentReuse.WidthPlacement.numeratorBit small
          (finIdentityBit small (WireAddress.littleEndianWire index))) =
      ControlledResidentReuse.WidthPlacement.numeratorBit large
        (finIdentityBit large
          (WireAddress.littleEndianWire ⟨index.val, by have bound := index.isLt; omega⟩)) := by
  apply carrierBit_eq
  change frameWires within
    (Fin.castAdd (1 + (1 + 1))
      (Fin.natAdd (Scanned.encoding small).width (WireAddress.littleEndianWire index))) = _
  unfold frameWires
  erw [append_left, append_right]
  apply Fin.ext
  change (Scanned.encoding large).width + (large - small + (small - 1 - index.val)) =
    (Scanned.encoding large).width + (large - 1 - index.val)
  have bound := index.isLt
  omega

/-- Full arbitrary C/N/W values, rather than only an asserted flag tuple, are recovered. -/
lemma source_flags_actual {small large : Nat} (within : small ≤ large)
    (state : ControlledResidentFrame.Data large) : (source within state).2 = state.2 := by
  apply ControlledResidentReuse.WidthPlacement.source_flags_eq
  intro bit
  rw [suffix_lens]
  rfl

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentWidthPlacement
