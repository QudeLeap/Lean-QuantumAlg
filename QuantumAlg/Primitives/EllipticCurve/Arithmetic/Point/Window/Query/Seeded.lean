/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Loading
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports.Field
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Enable

/-!
# Seeded operands and digit selection after a source lookup

Loading a source field preserves every bit of the other payload words and
the complete digit predicate. The seeded enable flag starts at zero, so
the following enable toggle gives precisely that digit predicate.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Query

noncomputable section

open EncodedBit EncodedBit.WindowLookup

variable {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
  (stream : Fin 2) (port : WordPort) (highRemaining lowWidth : Nat)
  (bounded : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ fieldWidth)
  (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ fieldWidth))

/-- The actual source XOR preserves every capacity bit of either other payload. -/
lemma loadedState_otherWord (state : Raw capacity) (other : WordPort) (different : port ≠ other) :
    other.value (loadedState within stream port highRemaining lowWidth bounded fits table state).1 =
      other.value state.1 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have retained := loadedState_observed within stream port highRemaining lowWidth bounded fits
    table state (pointBit capacity (other.bit capacity index)) (fun source same => by
      apply WordPort.bit_ports_disjoint capacity port other different
        (Frame.Field.index within source) index
      apply Fin.ext
      exact congrArg (fun wire : Fin (encoding capacity).width => wire.val) same)
  exact (WordPort.bit_get capacity other index _).symm.trans
    (retained.trans (WordPort.bit_get capacity other index state.1))

/-- The same real stream and address determine the digit before and after loading. -/
lemma loadedState_digitEnabled (state : Raw capacity) :
    Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded
        (loadedState within stream port highRemaining lowWidth bounded fits table state) =
      Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded state := by
  have readout (digit : Fin (highRemaining + lowWidth + 1)) :
      (digitBit capacity stream (highRemaining + lowWidth) bounded digit).get
          (loadedState within stream port highRemaining lowWidth bounded fits table state) =
        (digitBit capacity stream (highRemaining + lowWidth) bounded digit).get state := by
    apply loadedState_observed within stream port highRemaining lowWidth bounded fits table state
    intro index
    refine Fin.cases ?_ (fun address => ?_) digit
    · exact resultWord_stream within port index stream
    · exact resultWord_address within port index _
  unfold Control.digitEnabled
  simp only [readout]

/-- The same actual seed, lookup and Enable make F exactly the original whole-digit predicate. -/
lemma seeded_enabledLoaded_enable (modulus : Nat) (seedWithin : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address) :
    let positive := lt_of_lt_of_le (Nat.two_pow_pos lowWidth) (fits.trans within)
    let initial : Raw capacity :=
      (Inversion.Normal.Readout.seeded modulus capacity seedWithin input numerator flags,
        (address, 0))
    (Call.Phase.Enable.flag capacity positive).get
        (Enable.step capacity stream (highRemaining + lowWidth) bounded
          (loadedState within stream .work1 highRemaining lowWidth bounded fits table initial)).1 =
      Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial := by
  let positive : 0 < capacity :=
    lt_of_lt_of_le (Nat.two_pow_pos lowWidth) (fits.trans within)
  let initial : Raw capacity :=
    (Inversion.Normal.Readout.seeded modulus capacity seedWithin input numerator flags,
      (address, 0))
  have initialFlag : (Enable.outputBit capacity).get initial = false := by
    rw [← Call.Phase.Enable.window_flag capacity positive]
    exact Inversion.Normal.Readout.seeded_address_zero modulus capacity seedWithin
      input numerator flags _
  have loadedFlag : (Enable.outputBit capacity).get
      (loadedState within stream .work1 highRemaining lowWidth bounded fits table initial) =
        false :=
    (loadedState_observed within stream .work1 highRemaining lowWidth bounded fits table initial
      (Enable.outputBit capacity)
      (fun index => resultWord_pool within .work1 index ⟨1, by decide⟩)).trans initialFlag
  change (pointBit capacity (Call.Phase.Enable.flag capacity positive)).get _ = _
  rw [Call.Phase.Enable.window_flag]
  exact (Enable.step_output_of_zero capacity stream (highRemaining + lowWidth) bounded _
    loadedFlag).trans
      (loadedState_digitEnabled within stream .work1 highRemaining lowWidth bounded fits
        table initial)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Query
