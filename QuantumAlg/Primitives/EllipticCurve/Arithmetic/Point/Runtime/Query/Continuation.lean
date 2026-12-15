/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.StoredInput

/-!
# Values retained through ordinary query output

The measured field label clears the low source bits. The complete third
word, selector data and digit predicate survive loading and the ordinary
body. These statements concern complete labels and retain arbitrary high
payload bits.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables

private lemma clear_other_word {w : Nat} (other : WordPort) (different : .work1 ≠ other)
    (state : Window.Raw (w + 1)) :
    other.value (resultSetConstant (Window.resultWord (Nat.le_succ w) .work1) 0 state).1 =
      other.value state.1 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have outside (source : Fin w) :
      ((Window.resultWord (Nat.le_succ w) .work1).bit source).wire ≠
        (Window.pointBit (w + 1) (other.bit (w + 1) index)).wire :=
    GateSpec.prodLeftWire_ne (left := Frame.encoding (w + 1))
      (.prod Window.addressEncoding (Window.extraEncoding (w + 1)))
      (a := WordPort.work1.bit (w + 1) (Frame.Field.index (Nat.le_succ w) source))
      (b := other.bit (w + 1) index)
      (WordPort.bit_ports_disjoint (w + 1) .work1 other different
        (Frame.Field.index (Nat.le_succ w) source) index)
  have retained := resultSetConstant_observed (Window.resultWord (Nat.le_succ w) .work1)
    0 (Window.pointBit (w + 1) (other.bit (w + 1) index)) outside state
  exact (WordPort.bit_get (w + 1) other index _).symm.trans
    (retained.trans (WordPort.bit_get (w + 1) other index state.1))

variable {w : Nat} (positive : 0 < w) (stream : Fin 2) (highRemaining lowWidth : Nat)
  (bounded : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ w)

/-- The field-result label clears the low source bits and leaves its high bit unrestricted. -/
lemma ordinaryOutput_source_zero (occurrence : Fin 6)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (state : RuntimeBank.Prefix w) (index : Fin w) :
    ((Window.resultWord (Nat.le_succ w) .work1).bit index).get
      (ordinaryOutput w positive stream highRemaining lowWidth bounded fits occurrence
        table state).2 = false := by
  unfold ordinaryOutput
  rw [resultSetConstant_eq]
  simpa only [Fin.val_zero, Nat.zero_testBit] using
    resultSetConstant_get (Window.resultWord (Nat.le_succ w) .work1)
      (Window.resultWord_distinct (Nat.le_succ w) .work1) 0 _ index

/-- The complete third word survives source loading, the body, and field-result clearing. -/
lemma ordinaryOutput_multiplier_word (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (state : RuntimeBank.Prefix w) :
    (Window.QueryColumns.assignment occurrence).multiplier.value
        (ordinaryOutput w positive stream highRemaining lowWidth bounded fits occurrence
          table state).2.1 =
      (Window.QueryColumns.assignment occurrence).multiplier.value state.2.1 := by
  have different := (Window.QueryColumns.assignment occurrence).source_multiplier
  rw [Window.QueryColumns.assignment_source] at different
  unfold ordinaryOutput
  rw [resultSetConstant_eq, clear_other_word _ different,
    ordinaryBodyStep_multiplier_word positive stream (highRemaining + lowWidth) bounded
      occurrence ordinary, loadedState_eq]
  exact Window.Query.loadedState_otherWord (Nat.le_succ w) stream .work1
    highRemaining lowWidth bounded fits table state.2
    (Window.QueryColumns.assignment occurrence).multiplier different

private lemma cleanNumericInput_enabled
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (state : RuntimeBank.Prefix w) (clean : Window.CleanSelectorPool state.2) :
    (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get
      (ordinaryNumericInput stream (highRemaining + lowWidth) bounded
        (loadedState w stream .work1 highRemaining lowWidth bounded fits table state)).2.1 =
      Window.Control.digitEnabled (w + 1) stream (highRemaining + lowWidth) bounded state.2 := by
  have loadedClean := cleanSelector_of_metadata_eq _ state
    (loadedState_metadata w stream .work1 highRemaining lowWidth bounded fits table state) clean
  rw [numericInput_flag]
  change (Window.pointBit (w + 1)
    (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w))).get _ = _
  rw [Call.Phase.Enable.window_flag]
  exact (Window.Enable.step_output_of_zero (w + 1) stream
    (highRemaining + lowWidth) bounded _
    (Window.Enable.outputBit_clean (w + 1) _ loadedClean)).trans
      (digitEnabled_of_metadata_eq stream (highRemaining + lowWidth) bounded
        (loadedState w stream .work1 highRemaining lowWidth bounded fits table state) state
        (loadedState_metadata w stream .work1 highRemaining lowWidth bounded fits table state))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
