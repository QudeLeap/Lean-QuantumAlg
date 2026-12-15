/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Reused.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Wires

/-!
# Complete carrier payloads returned by the actual reused backward

The original saved-word orientation and the actual current complement
preserve all capacity bits of A. The full numerator remains zero when the
preceding measured reset cleared it. C/N/W and the complete intrinsic pool
come from the same assembled physical source; unselected high bits retain
their own real complement values.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call

noncomputable section

open EncodedBit
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

private lemma source_first_bit {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (index : Fin small) :
    (Frame.work1Bit capacity ⟨index.val, by have bound := index.isLt; omega⟩).get state =
      (Frame.work1Bit small index).get (Readout.source within state) := by
  have actual := source_read within (ControlledResidentReuse.WidthPlacement.registerBit small
    (SharedEEA.firstWordBit small ⟨index.val, by omega⟩)) state
  rw [Readout.A_lens] at actual
  exact actual.symm

variable (modulus capacity : Nat) (within : modulus.size ≤ capacity)
  (input : Fin (2 ^ modulus.size)) (state : Frame.Raw capacity)
  (pool : Pool modulus.size) (flags : ControlledResidentFrame.Flags)

/-- Saved physical order plus the same complement preserves every original A payload bit. -/
lemma reusedInitial_assemble_work1 :
    Frame.work1 (assemble within (ControlledResidentReuse.initial modulus input
      (Readout.savedA within state) pool flags) (complement within state)) =
      Frame.work1 state := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  by_cases low : index.val < modulus.size
  · have output := source_first_bit within
      (assemble within (ControlledResidentReuse.initial modulus input
        (Readout.savedA within state) pool flags) (complement within state)) ⟨index.val, low⟩
    rw [Frame.work1Bit_get, Frame.work1Bit_get, source_assemble, reusedInitial_work1] at output
    have original := source_first_bit within state ⟨index.val, low⟩
    rw [Frame.work1Bit_get, Frame.work1Bit_get] at original
    have oriented : WorkspaceReuse.reverseWord (Readout.savedA within state) =
        Frame.work1 (Readout.source within state) :=
      WorkspaceReuse.reverseWord_reverseWord _
    rw [oriented] at output
    exact output.trans original.symm
  · have output := Normal.Readout.outside_assemble within state
      (ControlledResidentReuse.initial modulus input (Readout.savedA within state) pool flags)
      (Frame.work1Bit capacity index)
      (Normal.Readout.Wires.first_high_outside within index (by omega))
    rw [Frame.work1Bit_get, Frame.work1Bit_get] at output
    exact output

/-- The same actual current complement keeps every high reset Y bit zero as well. -/
lemma reusedInitial_assemble_numerator (zero : Frame.numerator state = 0) :
    Frame.numerator (assemble within (ControlledResidentReuse.initial modulus input
      (Readout.savedA within state) pool flags) (complement within state)) = 0 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  simp only [Fin.val_zero, Nat.zero_testBit]
  by_cases low : index.val < modulus.size
  · have output := Readout.numerator_source_get within ⟨index.val, low⟩
      (assemble within (ControlledResidentReuse.initial modulus input
        (Readout.savedA within state) pool flags) (complement within state))
    rw [source_assemble] at output
    change (Frame.numerator (ControlledResidentReuse.initial modulus input
      (Readout.savedA within state) pool flags)).val.testBit index.val = _ at output
    rw [reusedInitial_numerator, Fin.val_zero, Nat.zero_testBit, Frame.numeratorBit_get] at output
    exact output.symm
  · have output := Normal.Readout.outside_assemble within state
      (ControlledResidentReuse.initial modulus input (Readout.savedA within state) pool flags)
      (Frame.numeratorBit capacity index)
      (Normal.Readout.Wires.numerator_high_outside within index (by omega))
    rw [Frame.numeratorBit_get, Frame.numeratorBit_get, zero] at output
    exact output.trans (Nat.zero_testBit index.val)

/-- The actual assembled carrier reads the same original C/N/W tuple as its source. -/
lemma reusedInitial_assemble_flags :
    (assemble within (ControlledResidentReuse.initial modulus input
      (Readout.savedA within state) pool flags) (complement within state)).2 = flags := by
  have actual := Readout.flags_actual within
    (assemble within (ControlledResidentReuse.initial modulus input
      (Readout.savedA within state) pool flags) (complement within state))
  rw [source_assemble, reusedInitial_flags] at actual
  exact actual.symm

/-- The complete selected source pool is exactly the returned original pool label. -/
lemma reusedInitial_assemble_pool :
    (Readout.source within (assemble within (ControlledResidentReuse.initial modulus input
      (Readout.savedA within state) pool flags) (complement within state))).1.1.2 = pool := by
  rw [source_assemble, reusedInitial_pool]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call
