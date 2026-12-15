/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Native.InPlace.Reuse.Words

/-!
# Reading the intrinsic frame from its carrier

The bit positions and saved word depend only on the embedding of registers.
They can be read before choosing the forward or backward EEA program.
-/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentReuse.WidthPlacement

noncomputable section

open QuantumAlg.EncodedBit
open BinaryLabelEncoding
open ControlledResidentWidthPlacement

/-- A complete original EEA source bit, lifted through the real resident product encoding. -/
def registerBit (wordWidth : Nat) (bit : EncodedBit (SharedEEA.encoding wordWidth)) :
    EncodedBit (ControlledResidentFrame.encoding wordWidth) :=
  prodLeftBit (OutputCopy.encoding wordWidth) ControlledResidentFrame.flagsEncoding
    (prodLeftBit (Scanned.encoding wordWidth) (finIdentity wordWidth)
      (Scanned.sourceBit wordWidth bit))

/-- Each original pool bit, including the conjunction, is a separate actual physical lens. -/
def poolBit (wordWidth : Nat) (bit : EncodedBit (poolEncoding wordWidth)) :
    EncodedBit (ControlledResidentFrame.encoding wordWidth) :=
  prodLeftBit (OutputCopy.encoding wordWidth) ControlledResidentFrame.flagsEncoding
    (prodLeftBit (Scanned.encoding wordWidth) (finIdentity wordWidth)
      (prodRightBit (SharedEEA.encoding wordWidth) (poolEncoding wordWidth) bit))

/-- Actual Y is the numerator field; its selected n positions must really have been reset. -/
def numeratorBit (wordWidth : Nat) (bit : EncodedBit (finIdentity wordWidth)) :
    EncodedBit (ControlledResidentFrame.encoding wordWidth) :=
  prodLeftBit (OutputCopy.encoding wordWidth) ControlledResidentFrame.flagsEncoding
    (prodRightBit (Scanned.encoding wordWidth) (finIdentity wordWidth) bit)

/-- Actual retained C/N/W systems, independently of the five internal source flags. -/
def flagBit (wordWidth : Nat) (bit : EncodedBit ControlledResidentFrame.flagsEncoding) :
    EncodedBit (ControlledResidentFrame.encoding wordWidth) :=
  prodRightBit (OutputCopy.encoding wordWidth) ControlledResidentFrame.flagsEncoding bit

lemma source_pool_eq {small large : Nat} (within : small ≤ large)
    (state : ControlledResidentFrame.Data large) (pool : Pool small)
    (reads : ∀ bit : EncodedBit (poolEncoding small),
      (carrierBit within (poolBit small bit)).get state = bit.get pool) :
    (source within state).1.1.2 = pool := by
  apply state_eq_of_get_eq (pool_encoding_total small)
  intro bit
  exact (source_read within (poolBit small bit) state).trans (reads bit)

lemma source_numerator_eq {small large : Nat} (within : small ≤ large)
    (state : ControlledResidentFrame.Data large) (numerator : Fin (2 ^ small))
    (reads : ∀ bit : EncodedBit (finIdentity small),
      (carrierBit within (numeratorBit small bit)).get state = bit.get numerator) :
    (source within state).1.2 = numerator := by
  apply state_eq_of_get_eq (encoding := finIdentity small) (fun label => ⟨label, rfl⟩)
  intro bit
  exact (source_read within (numeratorBit small bit) state).trans (reads bit)

lemma source_flags_eq {small large : Nat} (within : small ≤ large)
    (state : ControlledResidentFrame.Data large) (flags : ControlledResidentFrame.Flags)
    (reads : ∀ bit : EncodedBit ControlledResidentFrame.flagsEncoding,
      (carrierBit within (flagBit small bit)).get state = bit.get flags) :
    (source within state).2 = flags := by
  apply state_eq_of_get_eq flags_encoding_total
  intro bit
  exact (source_read within (flagBit small bit) state).trans (reads bit)

/-- The actual saved A is read through its intrinsic-width physical order after placement. -/
def savedPhysicalWord {small large : Nat} (within : small ≤ large)
    (state : ControlledResidentFrame.Data large) : Fin (2 ^ small) :=
  WorkspaceReuse.reverseWord (WorkspaceReuse.largeWord (source within state).1)

/-- Each saved-word bit is A's same actual physical position, rather than widened numeric A. -/
lemma savedPhysicalWord_read {small large : Nat} (within : small ≤ large)
    (state : ControlledResidentFrame.Data large) (index : Fin small) :
    (finIdentityBit small index).get (savedPhysicalWord within state) =
      (carrierBit within
        (registerBit small (firstWordBit small ⟨index.val, by omega⟩))).get state := by
  have actual := WorkspaceReuse.grouping_numerator_bit small (source within state).1 index
  rw [WorkspaceReuse.grouping_numerator] at actual
  apply actual.trans
  simpa only [registerBit, prodLeftBit, Scanned.sourceBit_get, firstWordBit_get] using
    source_read within (registerBit small (firstWordBit small ⟨index.val, by omega⟩)) state

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentReuse.WidthPlacement
