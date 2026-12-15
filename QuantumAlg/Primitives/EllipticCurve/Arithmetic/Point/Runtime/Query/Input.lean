/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Continuation.Stored
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Source
/-!
# Complete division input from the two actual stored queries
The second query uses the complete first output. Both complete target words
are replaced while the original EEA initialization, three tail systems, pool
and control suffix remain intact. Stored curve conditions discharge the
arithmetic bounds. The intrinsic source follows these actual full-word
updates, and flipping N changes only the corresponding source flag.
-/
namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open MAU.Inversion.SharedEEA.Scanned
private lemma full_set_value {capacity : Nat} (port : WordPort)
    (value : Fin (2 ^ capacity)) (state : Frame.Raw capacity) :
    port.value (resultSetConstant
      (⟨port.bit capacity⟩ : Word (Frame.encoding capacity) capacity) value state) = value := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  exact (WordPort.bit_get capacity port index _).symm.trans
    (resultSetConstant_get
      (⟨port.bit capacity⟩ : Word (Frame.encoding capacity) capacity)
      (WordPort.bit_index_injective capacity port) value state index)
private lemma update_actual_value {capacity : Nat} {Left Right : Type} (port : WordPort)
    (before after : Left × (Frame.Raw capacity × Right)) (value : Fin (2 ^ capacity))
    (updated : after = (before.1, (resultSetConstant
      (⟨port.bit capacity⟩ : Word (Frame.encoding capacity) capacity) value before.2.1,
        before.2.2))) :
    after = (before.1, (resultSetConstant
      (⟨port.bit capacity⟩ : Word (Frame.encoding capacity) capacity)
      (port.value after.2.1) before.2.1, before.2.2)) := by
  have actual := congrArg (fun label : Left × (Frame.Raw capacity × Right) =>
    port.value label.2.1) updated
  dsimp only at actual
  rw [full_set_value] at actual
  rw [actual]
  exact updated
/-- Replace the two complete arithmetic operands while retaining the original surrounding label. -/
private def withOperands {w : Nat} (initial : RuntimeBank.Prefix w)
    (denominator numerator : Fin (2 ^ (w + 1))) : RuntimeBank.Prefix w :=
  (initial.1, (resultSetConstant
    (⟨WordPort.numerator.bit (w + 1)⟩ : Word (Frame.encoding (w + 1)) (w + 1)) numerator
    (resultSetConstant
      (⟨WordPort.work2.bit (w + 1)⟩ : Word (Frame.encoding (w + 1)) (w + 1)) denominator
      initial.2.1), initial.2.2))
private lemma withOperands_of_updates {w : Nat} (initial middle after : RuntimeBank.Prefix w)
    (first : middle = (initial.1, (resultSetConstant
      (⟨WordPort.work2.bit (w + 1)⟩ : Word (Frame.encoding (w + 1)) (w + 1))
      (Frame.work2 middle.2.1) initial.2.1, initial.2.2)))
    (second : after = (middle.1, (resultSetConstant
      (⟨WordPort.numerator.bit (w + 1)⟩ : Word (Frame.encoding (w + 1)) (w + 1))
      (Frame.numerator after.2.1) middle.2.1, middle.2.2)))
    (denominator : Frame.work2 after.2.1 = Frame.work2 middle.2.1) :
    after = withOperands initial (Frame.work2 after.2.1) (Frame.numerator after.2.1) := by
  unfold withOperands
  rw [denominator]
  exact second.trans (congrArg
    (fun state : RuntimeBank.Prefix w => (state.1, (resultSetConstant
      (⟨WordPort.numerator.bit (w + 1)⟩ : Word (Frame.encoding (w + 1)) (w + 1))
      (Frame.numerator after.2.1) state.2.1, state.2.2))) first)
/-- The intrinsic initial EEA frame with the actual complete output operands. -/
private def divisionSource {w : Nat} (curve : CurveSpec w) (state : RuntimeBank.Prefix w)
    (flags : Frame.Controls) : ControlledResidentFrame.Data curve.field.modulus.size :=
  ControlledResident.initial curve.field.modulus
    (Frame.Field.lowWord curve.field.modulus.size (Frame.work2 state.2.1))
    (Frame.Field.lowWord curve.field.modulus.size (Frame.numerator state.2.1))
    (0, (0, false)) flags
private lemma withOperands_source {w : Nat} (curve : CurveSpec w)
    (input numerator : Fin (2 ^ (w + 1))) (flags : Frame.Controls) (address : Window.Address)
    (after : RuntimeBank.Prefix w)
    (updated : after = withOperands (storedSeedInitial (w := w) curve input numerator flags address)
      (Frame.work2 after.2.1) (Frame.numerator after.2.1)) :
    Inversion.Readout.source (Nat.size_le.mpr curve.field.extendedWord.isLt) after.2.1 =
      divisionSource (w := w) curve after flags := by
  have actual := congrArg (fun state : RuntimeBank.Prefix w => state.2.1) updated
  dsimp only [withOperands] at actual
  conv_lhs => rw [actual]
  exact Inversion.Call.seeded_operands_source curve.field.modulus (w + 1)
    (Nat.size_le.mpr curve.field.extendedWord.isLt) input numerator _ _ flags
private lemma normalFlip_source {w : Nat} (curve : CurveSpec w)
    (after : RuntimeBank.Prefix w) (flags : Frame.Controls)
    (source : Inversion.Readout.source (Nat.size_le.mpr curve.field.extendedWord.isLt)
      after.2.1 = divisionSource curve after flags) :
    Inversion.Readout.source (Nat.size_le.mpr curve.field.extendedWord.isLt)
        ((Window.Control.normalBit (w + 1)).flip after.2).1 =
      divisionSource curve after (flags.1, (!flags.2.1, flags.2.2)) := by
  have actualFlags : after.2.1.2 = flags :=
    (Inversion.Readout.flags_actual (Nat.size_le.mpr curve.field.extendedWord.isLt)
      after.2.1).symm.trans (congrArg Prod.snd source)
  change Inversion.Readout.source (Nat.size_le.mpr curve.field.extendedWord.isLt)
    (after.2.1.1, (after.2.1.2.1, (!after.2.1.2.2.1, after.2.1.2.2.2))) = _
  rw [actualFlags, Inversion.Call.source_withFlags, source]
  rfl
/-- The actual digit controlling the current query at a complete runtime label. -/
private def initialDigit {w : Nat} (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (initial : RuntimeBank.Prefix w) : Bool :=
  Window.Control.digitEnabled (w + 1) stream width bounded initial.2
/-- The complete target value read by the given query occurrence. -/
private def initialTarget {w : Nat} (occurrence : Fin 6)
    (initial : RuntimeBank.Prefix w) : Nat :=
  ((Window.QueryColumns.assignment occurrence).target.value initial.2.1).val
variable {ctx : RuntimeCtx .quantum} {w : Nat} (positive : 0 < w) (stream : Fin 2)
  (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
  (fits : 2 ^ lowWidth ≤ w)
  (frame : TableFrame ctx w (2 ^ (highRemaining + lowWidth + 1)))
  (curve : CurveSpec w) (store : Store ctx)
  (point : ClassicalAlgorithms.EllipticCurve.Point curve)
  (tableValues : TableFrame.TableValue curve frame point store)
  (input numerator : Fin (2 ^ (w + 1))) (flags : Frame.Controls) (address : Window.Address)
private lemma seed_source_zero (index : Fin w) :
    ((Window.resultWord (Nat.le_succ w) .work1).bit index).get
      (storedSeedInitial (w := w) curve input numerator flags address).2 = false := by
  change (Frame.work1Bit (w + 1) (Frame.Field.index (Nat.le_succ w) index)).get
    (Inversion.Normal.Readout.seeded curve.field.modulus (w + 1)
      (Nat.size_le.mpr curve.field.extendedWord.isLt) input numerator flags) = false
  rw [Frame.work1Bit_get, Inversion.Normal.Readout.seeded_work1_zero]
  exact Nat.zero_testBit _
variable (firstBound :
  initialDigit stream (highRemaining + lowWidth) bounded
      (storedSeedInitial (w := w) curve input numerator flags address) = true →
    initialTarget 0 (storedSeedInitial (w := w) curve input numerator flags address) <
      curve.field.modulus)
  (secondBound :
  initialDigit stream (highRemaining + lowWidth) bounded
      (storedSeedInitial (w := w) curve input numerator flags address) = true →
    initialTarget 1 (storedSeedInitial (w := w) curve input numerator flags address) <
      curve.field.modulus)
  (selected : initialDigit stream (highRemaining + lowWidth) bounded
    (storedSeedInitial (w := w) curve input numerator flags address) = true)
include tableValues firstBound secondBound selected in
/-- Both actual complete target replacements retain every other coordinate of the same seed. -/
lemma storedFirstTwo_updates :
    let initial := storedSeedInitial (w := w) curve input numerator flags address
    let after := firstTwoOutput w positive stream highRemaining lowWidth bounded fits
      (storedColumn frame store 0) (storedColumn frame store 1) initial
    after = withOperands initial (Frame.work2 after.2.1) (Frame.numerator after.2.1) := by
  intro initial after
  let middle := storedFirstOutput positive stream highRemaining lowWidth bounded fits
    frame curve store input numerator flags address
  have firstSelected := (storedSeededNumericInput_enabled stream highRemaining lowWidth bounded
    fits curve input numerator flags address (storedColumn frame store 0)).trans selected
  have firstDomain := storedSeededNumericInput_admitted stream highRemaining lowWidth bounded fits
    frame curve 0 store point tableValues input numerator flags address firstBound firstSelected
  have firstUpdate := update_actual_value .work2 initial middle _
    (ordinaryOutput_update positive stream highRemaining lowWidth bounded fits 0 (by decide)
      curve.field (storedColumn frame store 0) initial (seed_source_zero curve input numerator
        flags address)
      (loadedNumericInput_workspace stream highRemaining lowWidth bounded fits
        (storedColumn frame store 0) initial)
      firstSelected firstDomain.1 firstDomain.2)
  have secondSelected := (storedSecond_enabled positive stream highRemaining lowWidth bounded
    fits frame curve store input numerator flags address).trans selected
  have secondDomain := storedSecond_admitted positive stream highRemaining lowWidth bounded fits
    frame curve store point tableValues input numerator flags address secondBound secondSelected
  have workspace := (loadedNumericInput_workspace stream highRemaining lowWidth bounded fits
    (storedColumn frame store 1) middle).trans
      (storedFirst_workspace positive stream highRemaining lowWidth bounded fits frame curve
        store point tableValues input numerator flags address firstBound)
  have secondUpdate := update_actual_value .numerator middle after _
    (ordinaryOutput_update positive stream highRemaining lowWidth bounded fits 1 (by decide)
      curve.field (storedColumn frame store 1) middle
      (ordinaryOutput_source_zero positive stream highRemaining lowWidth bounded fits 0
        (storedColumn frame store 0) initial)
      workspace secondSelected secondDomain.1 secondDomain.2)
  have denominator : Frame.work2 after.2.1 = Frame.work2 middle.2.1 :=
    ordinaryOutput_multiplier_word positive stream highRemaining lowWidth bounded fits 1
      (by decide) (storedColumn frame store 1) middle
  exact withOperands_of_updates initial middle after firstUpdate secondUpdate denominator
include tableValues firstBound secondBound selected in
/-- The actual two-query label has the complete EEA initial source with its new full operands. -/
lemma storedFirstTwo_source :
    let after := firstTwoOutput w positive stream highRemaining lowWidth bounded fits
      (storedColumn frame store 0) (storedColumn frame store 1)
      (storedSeedInitial (w := w) curve input numerator flags address)
    Inversion.Readout.source (Nat.size_le.mpr curve.field.extendedWord.isLt) after.2.1 =
      divisionSource (w := w) curve after flags := by
  intro after
  exact withOperands_source curve input numerator flags address after
    (storedFirstTwo_updates positive stream highRemaining lowWidth bounded fits
      frame curve store point tableValues input numerator flags address
      firstBound secondBound selected)
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
