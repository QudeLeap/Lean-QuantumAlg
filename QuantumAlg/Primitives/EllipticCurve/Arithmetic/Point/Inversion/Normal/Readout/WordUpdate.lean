/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame.Field
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports.Field
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Payload
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement.Coordinates.Words
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Layout
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.RegisterFrame
import all QuantumAlg.Components.Encoded.BitGates.BitEquality
import all QuantumAlg.Components.Encoded.BitGates.GateSpec
import all QuantumAlg.Components.Encoded.BitGates.Word.ConstantXor
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber.Set
import all QuantumAlg.Util.Nat.FixedWidth

/-!
# Full-word label updates on the same seeded point frame

Replacing the named X or Y payload updates the corresponding seed parameter
and preserves every other physical coordinate. The label setters describe
values produced by actual arithmetic or measurement; they do not supply an
executable overwrite operation. High payload bits, all three Work2 padding
positions, source metadata, pool, controls and window suffix are retained.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal

namespace Readout

noncomputable section

open EncodedBit EncodedBit.WindowLookup
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

private def eraseX {capacity : Nat} (state : Frame.Raw capacity) : Frame.Raw capacity :=
  ((({ state.1.1.1 with secondWord := 0 }, state.1.1.2), state.1.2), state.2)

private def restoreX {capacity : Nat} (state : Frame.Raw capacity)
    (value : BitVec (capacity + 3)) : Frame.Raw capacity :=
  ((({ state.1.1.1 with secondWord := value }, state.1.1.2), state.1.2), state.2)

private lemma restoreX_eraseX {capacity : Nat} (state : Frame.Raw capacity) :
    restoreX (eraseX state) state.1.1.1.secondWord = state := rfl

private lemma eraseX_setWord {capacity : Nat} (value : Fin (2 ^ capacity))
    (state : Frame.Raw capacity) :
    eraseX (resultSetConstant (payloadWord capacity .work2) value state) = eraseX state := by
  unfold resultSetConstant Word.xorConstantStep Word.xorConstantGates
  apply GateSpec.stepList_preserves_of_targetFlipPreserves
  intro gate member
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
  intro current
  rfl

private lemma extendedX_read {capacity : Nat} (index : Fin (capacity + 3))
    (state : Frame.Raw capacity) :
    (Frame.work2ExtendedBit capacity index).get state =
      state.1.1.1.secondWord.getMsbD index.val :=
  SharedEEA.secondWordBit_get capacity index state.1.1.1

private lemma setX_tail {capacity : Nat} (index : Fin (capacity + 3))
    (outside : capacity ≤ index.val) (value : Fin (2 ^ capacity)) (state : Frame.Raw capacity) :
    (resultSetConstant (payloadWord capacity .work2) value state).1.1.1.secondWord.getMsbD
        index.val = state.1.1.1.secondWord.getMsbD index.val := by
  have position : (Frame.work2ExtendedBit capacity index).wire.val =
      capacity + 3 + index.val := SharedEEA.secondWordBit_wire capacity index
  have actual := resultSetConstant_observed (payloadWord capacity .work2) value
    (Frame.work2ExtendedBit capacity index) (by
      intro bit same
      have positions := congrArg Fin.val same
      change (WordPort.work2.bit capacity bit).wire.val = _ at positions
      rw [WordPort.bit_wire, position] at positions
      simp only [WordPort.physicalIndex] at positions
      have bound := bit.isLt
      omega) state
  exact (extendedX_read index _).symm.trans (actual.trans (extendedX_read index state))

private lemma setX_of_fields {capacity : Nat} (first second : Frame.Raw capacity)
    (value : Fin (2 ^ capacity)) (fixed : eraseX first = eraseX second)
    (word : Frame.work2 second = value)
    (padding : ∀ index : Fin (capacity + 3), capacity ≤ index.val →
      first.1.1.1.secondWord.getMsbD index.val = second.1.1.1.secondWord.getMsbD index.val) :
    resultSetConstant (payloadWord capacity .work2) value first = second := by
  have sameWord :
      (resultSetConstant (payloadWord capacity .work2) value first).1.1.1.secondWord =
        second.1.1.1.secondWord := by
    apply BitVec.eq_of_getMsbD_eq
    intro index bound
    by_cases low : index < capacity
    · let bit : Fin capacity := ⟨index, low⟩
      have actual := resultSetConstant_get (payloadWord capacity .work2)
        (WordPort.bit_index_injective capacity .work2) value first bit
      have desired := (Frame.work2Bit_get capacity bit second).trans
        (congrArg (fun value : Fin (2 ^ capacity) => value.val.testBit bit.val) word)
      exact (extendedX_read ⟨index, bound⟩ _).symm.trans
        (actual.trans (desired.symm.trans (extendedX_read ⟨index, bound⟩ second)))
    · have high : capacity ≤ index := by omega
      exact (setX_tail ⟨index, bound⟩ high value first).trans
        (padding ⟨index, bound⟩ high)
  exact (restoreX_eraseX _).symm.trans
    ((congrArg₂ restoreX ((eraseX_setWord value first).trans fixed) sameWord).trans
      (restoreX_eraseX second))

private lemma blank_X_tail {capacity : Nat} (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (index : Fin (capacity + 3)) (outside : capacity ≤ index.val) :
    (blank capacity input numerator flags).1.1.1.secondWord.getMsbD index.val = false := by
  change ((BitVec.ofFin input).setWidth (capacity + 3)).reverse.getMsbD index.val = false
  have zero : input.val.testBit index.val = false :=
    Nat.testBit_eq_false_of_lt
      (input.isLt.trans_le (Nat.pow_le_pow_right (by decide) outside))
  simp only [BitVec.getMsbD_reverse, BitVec.getLsbD_setWidth, index.isLt,
    decide_true, Bool.true_and]
  change input.val.testBit index.val = false
  exact zero

private lemma eraseX_residentBlank (capacity : Nat)
    (first second : BitVec (capacity + 3)) (pool : Pool capacity)
    (flags : Frame.Controls) (numerator : Fin (2 ^ capacity)) :
    eraseX (ControlledResidentSeed.blank capacity first pool flags numerator) =
      eraseX (ControlledResidentSeed.blank capacity second pool flags numerator) := by
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · apply Registers.ext_fields <;> rfl
      · rfl
    · rfl
  · rfl

private lemma eraseX_blank {capacity : Nat} (first second numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) :
    eraseX (blank capacity first numerator flags) =
      eraseX (blank capacity second numerator flags) := by
  exact eraseX_residentBlank capacity
    ((BitVec.ofFin first).setWidth (capacity + 3))
    ((BitVec.ofFin second).setWidth (capacity + 3)) (0, (0, false)) flags numerator

private lemma blank_setX {capacity : Nat} (first second numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) :
    resultSetConstant (payloadWord capacity .work2) second (blank capacity first numerator flags) =
      blank capacity second numerator flags := by
  apply setX_of_fields (blank capacity first numerator flags)
    (blank capacity second numerator flags) second (eraseX_blank first second numerator flags)
    (blank_work2 capacity second numerator flags)
  intro index outside
  exact (blank_X_tail first numerator flags index outside).trans
    (blank_X_tail second numerator flags index outside).symm

private lemma setY_shape {capacity : Nat} (state : Frame.Raw capacity)
    (value : Fin (2 ^ capacity)) :
    resultSetConstant (payloadWord capacity .numerator) value state =
      Point.Inversion.Call.withNumerator state value :=
  Point.Inversion.Call.numeratorOutcome_eq value state

private lemma assembled_read {small capacity : Nat} (within : small ≤ capacity)
    (bit : EncodedBit (ControlledResidentFrame.encoding small))
    (initial : ControlledResidentFrame.Data small) (saved : Complement within) :
    (carrierBit within bit).get (assemble within initial saved) = bit.get initial := by
  have actual := source_read within bit (assemble within initial saved)
  simpa only [source, assemble, Equiv.apply_symm_apply] using actual.symm

private lemma assembled_setWord {small capacity : Nat} (within : small ≤ capacity)
    (port : WordPort) (value : Fin (2 ^ capacity))
    (firstSource secondSource : ControlledResidentFrame.Data small)
    (firstBlank secondBlank : Frame.Raw capacity)
    (sourceUpdate : Point.Inversion.Readout.source within
      (resultSetConstant (payloadWord capacity port) value
        (assemble within firstSource (complement within firstBlank))) = secondSource)
    (blankUpdate : resultSetConstant (payloadWord capacity port) value firstBlank = secondBlank)
    (valueRead : port.value (assemble within secondSource (complement within secondBlank)) =
      value) :
    resultSetConstant (payloadWord capacity port) value
        (assemble within firstSource (complement within firstBlank)) =
      assemble within secondSource (complement within secondBlank) := by
  apply resultSetConstant_eq_of_readouts (Frame.encoding_surjective capacity)
    (payloadWord capacity port) (WordPort.bit_index_injective capacity port)
  · intro index
    exact (WordPort.bit_get capacity port index _).trans
      (congrArg (fun word : Fin (2 ^ capacity) => word.val.testBit index.val) valueRead)
  · intro observed outside
    symm
    by_cases selected : observed.wire ∈ Set.range (subsystem within).wires
    · obtain ⟨wire, same⟩ := selected
      let bit := fullBit (encoding_total small) wire
      have lens : carrierBit within bit = observed := eq_of_wire_eq _ _ same
      let original := assemble within firstSource (complement within firstBlank)
      let updated := resultSetConstant (payloadWord capacity port) value original
      have selected := (source_read within bit updated).symm.trans
        (congrArg bit.get sourceUpdate)
      have before := (resultSetConstant_observed (payloadWord capacity port) value
        observed outside original).symm
      rw [lens] at selected
      refine (before.trans selected).trans ?_
      rw [← lens, assembled_read]
    · rw [outside_assemble within firstBlank firstSource observed selected,
        outside_assemble within secondBlank secondSource observed selected]
      exact (resultSetConstant_observed _ _ observed outside firstBlank).symm.trans
        (congrArg observed.get blankUpdate)

variable (modulus capacity : Nat) (within : modulus.size ≤ capacity)
  (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)

/-- A full physical X replacement returns the same seeded label at the supplied complete X. -/
lemma seeded_setWork2 (value : Fin (2 ^ capacity)) :
    resultSetConstant (payloadWord capacity .work2) value
        (seeded modulus capacity within input numerator flags) =
      seeded modulus capacity within value numerator flags := by
  apply assembled_setWord within .work2 value
  · exact Point.Inversion.Call.seeded_work2_set_source modulus capacity within
      input numerator value flags
  · exact blank_setX input value numerator flags
  · exact seeded_work2 modulus capacity within value numerator flags

/-- A full physical Y replacement retains the same source, padding, metadata, pool and C/N/W. -/
lemma seeded_setNumerator (value : Fin (2 ^ capacity)) :
    resultSetConstant (payloadWord capacity .numerator) value
        (seeded modulus capacity within input numerator flags) =
      seeded modulus capacity within input value flags := by
  apply assembled_setWord within .numerator value
  · let initial := seeded modulus capacity within input numerator flags
    have selected := congrArg (Point.Inversion.Readout.source within) (setY_shape initial value)
    unfold initial at selected
    rw [Point.Inversion.Call.source_withNumerator] at selected
    unfold Point.Inversion.Readout.source at selected
    rw [seeded_source] at selected
    exact selected
  · exact setY_shape _ _
  · exact seeded_numerator modulus capacity within input value flags

/-- The real window's entire X word updates one seeded label parameter and no suffix system. -/
lemma seeded_window_setWork2 (value : Fin (2 ^ capacity))
    (suffix : Fin (2 ^ 15) × Fin (2 ^ Window.extraWidth capacity)) :
    resultSetConstant (Window.resultWord (Nat.le_refl capacity) .work2) value
        (seeded modulus capacity within input numerator flags, suffix) =
      (seeded modulus capacity within value numerator flags, suffix) := by
  rw [window_setWord, seeded_setWork2]

/-- The real window's entire Y word updates one seeded label parameter and no suffix system. -/
lemma seeded_window_setNumerator (value : Fin (2 ^ capacity))
    (suffix : Fin (2 ^ 15) × Fin (2 ^ Window.extraWidth capacity)) :
    resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator) value
        (seeded modulus capacity within input numerator flags, suffix) =
      (seeded modulus capacity within input value flags, suffix) := by
  rw [window_setWord, seeded_setNumerator]

end

end Readout

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal
