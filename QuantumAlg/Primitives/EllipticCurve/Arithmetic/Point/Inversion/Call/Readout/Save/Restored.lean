/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save.Recovered
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded
import all QuantumAlg.Components.Encoded.BitGates.StateEquality
import all QuantumAlg.Components.Encoded.BitGates.BitEquality

/-!
# Complete original seed metadata after the genuine fresh backward

The saved A and reset Y are the only differences from the original full seed.
Every intrinsic tail, metadata field, pool bit and unselected capacity system
is retained. In particular the reset complement is compared with the equally
reset seed, rather than incorrectly identified with its pre-reset value.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call

noncomputable section

open EncodedBit EncodedBit.WindowLookup
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

private lemma savedA_withSavedWord {small capacity : Nat} (within : small ≤ capacity)
    (value : Fin (2 ^ capacity)) (state : Frame.Raw capacity) :
    Readout.savedA within (withSavedWord value state) =
      WorkspaceReuse.reverseWord (Frame.Field.lowWord small value) := by
  rw [Readout.savedA_original]
  apply congrArg WorkspaceReuse.reverseWord
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have actual := source_first_bit within (withSavedWord value state) index
  rw [Frame.work1Bit_get, Frame.work1Bit_get, withSavedWord_work1] at actual
  exact actual.symm.trans (Frame.Field.lowWord_testBit small value index).symm

private def restoredSeed (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator value : Fin (2 ^ capacity)) (flags : Frame.Controls) : Frame.Raw capacity :=
  withNumerator (withSavedWord value
    (Normal.Readout.seeded modulus capacity within input numerator flags)) 0

private lemma restoredSeed_source (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator value : Fin (2 ^ capacity)) (flags : Frame.Controls) :
    Readout.source within (restoredSeed modulus capacity within input numerator value flags) =
      ControlledResidentReuse.initial modulus (Frame.Field.lowWord modulus.size input)
        (WorkspaceReuse.reverseWord (Frame.Field.lowWord modulus.size value))
        (0, (0, false)) flags := by
  let seed := Normal.Readout.seeded modulus capacity within input numerator flags
  let current := restoredSeed modulus capacity within input numerator value flags
  have saved : Readout.savedA within current =
      WorkspaceReuse.reverseWord (Frame.Field.lowWord modulus.size value) :=
    (savedA_withNumerator within (withSavedWord value seed) 0).trans
      (savedA_withSavedWord within value seed)
  have initial := ControlledResidentReuse.initial_of_saved_reset modulus
    (Frame.Field.lowWord modulus.size input) (0, (0, false)) flags (Readout.source within current)
  have retained (bit : EncodedBit (SharedEEA.encoding modulus.size))
      (outside : modulus.size ≤ bit.wire.val) :
      bit.get (Readout.source within current).1.1.1 =
        bit.get (ControlledResident.initial modulus (Frame.Field.lowWord modulus.size input)
          0 (0, (0, false)) flags).1.1.1 := by
    have reading := source_read within
      (ControlledResidentReuse.WidthPlacement.registerBit modulus.size bit) current
    have reset := register_withNumerator within (withSavedWord value seed) 0 bit
    have saving := withSavedWord_register_other within value seed bit outside
    have original := (source_read within
      (ControlledResidentReuse.WidthPlacement.registerBit modulus.size bit) seed).symm
    rw [Normal.Readout.seeded_source] at original
    exact reading.trans (reset.trans (saving.trans original))
  have clean := selectedCleanPool_withNumerator within (withSavedWord value seed) 0
    (withSavedWord_clean within value seed
      (Normal.Readout.seeded_selectedCleanPool modulus capacity within input numerator flags))
  have pool := selectedCleanPool_source within current clean
  have reset : (Readout.source within current).1.2 = 0 := by
    change (Readout.source within (withNumerator (withSavedWord value seed) 0)).1.2 = 0
    rw [source_withNumerator_zero]
  have sameFlags : (Readout.source within current).2 = flags :=
    (Readout.flags_actual within current).trans
      ((withSavedWord_flags value seed).trans
        (Normal.Readout.seeded_flags modulus capacity within input numerator flags))
  have complete := initial retained pool reset sameFlags
  change Readout.source within current = ControlledResidentReuse.initial modulus
    (Frame.Field.lowWord modulus.size input) (Readout.savedA within current)
    (0, (0, false)) flags at complete
  rw [saved] at complete
  exact complete

private lemma setWord_read_congr {Data : Type} {encoding : BinaryLabelEncoding Data}
    {width : Nat} (word : Word encoding width)
    (distinct : Function.Injective fun index => (word.bit index).wire)
    (value : Fin (2 ^ width)) (first second : Data) (observed : EncodedBit encoding)
    (same : observed.get first = observed.get second) :
    observed.get (resultSetConstant word value first) =
      observed.get (resultSetConstant word value second) := by
  by_cases selected : ∃ index, (word.bit index).wire = observed.wire
  · obtain ⟨index, wire⟩ := selected
    rw [← eq_of_wire_eq (word.bit index) observed wire,
      resultSetConstant_get word distinct, resultSetConstant_get word distinct]
  · have outside : ∀ index, (word.bit index).wire ≠ observed.wire :=
      fun index wire => selected ⟨index, wire⟩
    exact (resultSetConstant_observed word value observed outside first).trans
      (same.trans (resultSetConstant_observed word value observed outside second).symm)

private lemma savedReset_read_congr {capacity : Nat} (value : Fin (2 ^ capacity))
    (first second : Frame.Raw capacity) (observed : EncodedBit (Frame.encoding capacity))
    (same : observed.get first = observed.get second) :
    observed.get (withNumerator (withSavedWord value first) 0) =
      observed.get (withNumerator (withSavedWord value second) 0) := by
  rw [← numeratorOutcome_eq, ← numeratorOutcome_eq]
  apply setWord_read_congr
    (⟨Frame.numeratorBit capacity⟩ : Word (Frame.encoding capacity) capacity)
    (WordPort.bit_index_injective capacity .numerator)
  exact setWord_read_congr
    (⟨Frame.work1Bit capacity⟩ : Word (Frame.encoding capacity) capacity)
    (WordPort.bit_index_injective capacity .work1) value first second observed same

/-- Every original physical coordinate returns to the seed, except saved A and the real reset Y. -/
lemma recoveredNormal_restoredSeed (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (positive : 0 < (Frame.Field.lowWord modulus.size input).val)
    (bounded : (Frame.Field.lowWord modulus.size input).val < modulus)
    (value : Fin (2 ^ capacity)) :
    recoveredNormal modulus capacity within input numerator flags positive bounded value =
      withNumerator (withSavedWord value
        (Normal.Readout.seeded modulus capacity within input numerator flags)) 0 := by
  have saved := (savedA_withNumerator within
    (savedNormal modulus capacity within input numerator flags positive bounded value) 0).trans
      (savedA_withSavedWord within value _)
  have flagsSame := savedNormal_flags modulus capacity within input numerator flags
    positive bounded value
  change Readout.savedA within
    (clearedNormal modulus capacity within input numerator flags positive bounded value) = _
    at saved
  change (clearedNormal modulus capacity within
    input numerator flags positive bounded value).2 = flags at flagsSame
  have sourceSame := restoredSeed_source modulus capacity within input numerator value flags
  apply state_eq_of_get_eq (Frame.encoding_surjective capacity)
  intro observed
  by_cases selected : observed.wire ∈ Set.range (subsystem within).wires
  · obtain ⟨wire, same⟩ := selected
    let bit := fullBit (encoding_total modulus.size) wire
    have lens : carrierBit within bit = observed := eq_of_wire_eq _ _ same
    rw [← lens, ← source_read, ← source_read]
    change bit.get (Readout.source within (assemble within _ _)) =
      bit.get (Readout.source within (restoredSeed modulus capacity within
        input numerator value flags))
    rw [source_assemble, sourceSame, saved, flagsSame]
  · have retained := Normal.Readout.outside_assemble within
      (clearedNormal modulus capacity within input numerator flags positive bounded value)
      (ControlledResidentReuse.initial modulus (Frame.Field.lowWord modulus.size input)
        (Readout.savedA within
          (clearedNormal modulus capacity within input numerator flags positive bounded value))
        (0, (0, false))
        (clearedNormal modulus capacity within input numerator flags positive bounded value).2)
      observed selected
    apply retained.trans
    apply savedReset_read_congr
    exact (Normal.Readout.output_outside modulus capacity within input numerator flags
      positive bounded observed selected).trans
        (Normal.Readout.outside_assemble within
          (Normal.Readout.blank capacity input numerator flags)
          (ControlledResident.initial modulus (Frame.Field.lowWord modulus.size input)
            (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags)
          observed selected).symm

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call
