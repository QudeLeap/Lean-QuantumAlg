/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Seeded
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded.Input

/-! # Actual sparse numerical query prepared -/

/-! # Actual seeded query words and the complete mathematical cleared source label. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit BinaryLabelEncoding EncodedBit.WindowLookup
noncomputable section

lemma stream_port_value (capacity : Nat) (stream : Fin 2) (port : WordPort)
    (state : Raw capacity) :
    port.value ((streamPlacement capacity stream).grouping state).1 = port.value state.1 := by
  rw [streamPlacement_grouping]
  split_ifs <;> cases port <;> rfl

lemma enable_port_value (capacity : Nat) (stream : Fin 2) (port : WordPort)
    (width : Nat) (bounded : width ≤ 15) (state : Raw capacity) :
    port.value (Enable.step capacity stream width bounded state).1 = port.value state.1 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have retained := Enable.step_other capacity stream width bounded
    ((resultWord (Nat.le_refl capacity) port).bit index)
    (resultWord_pool (Nat.le_refl capacity) port index ⟨1, by decide⟩).symm state
  change (port.bit capacity index).get (Enable.step capacity stream width bounded state).1 =
    (port.bit capacity index).get state.1 at retained
  exact (WordPort.bit_get capacity port index _).symm.trans
    (retained.trans (WordPort.bit_get capacity port index _))

lemma prepared_port_value (capacity : Nat) (stream : Fin 2) (port : WordPort)
    (width : Nat) (bounded : width ≤ 15) (state : Raw capacity) :
    port.value (Query.Sparse.Sequence.preparedPoint stream width bounded state) =
      port.value state.1 :=
  (stream_port_value capacity stream port (Enable.step capacity stream width bounded state)).trans
    (enable_port_value capacity stream port width bounded state)

lemma prepared_seeded_loaded_flags (capacity : Nat) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (modulus : Nat) (seedWithin : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (flag : Fin 3) :
    (arithmeticFlag capacity flag).get
      (Query.Sparse.Sequence.preparedPoint stream (highRemaining + lowWidth) bounded
        (Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth bounded
          fits table (Inversion.Normal.Readout.seeded modulus capacity seedWithin
            input numerator flags, (address, 0)))) = false := by
  have clean := Query.seeded_enabledLoadedFlags (Nat.le_refl capacity) stream
    highRemaining lowWidth bounded fits table modulus seedWithin input numerator flags address flag
  fin_cases flag <;>
    unfold Query.Sparse.Sequence.preparedPoint <;>
    rw [streamPlacement_grouping] <;>
    split_ifs <;>
    exact clean

lemma seeded_loaded_clear (capacity : Nat) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (modulus : Nat) (seedWithin : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address) :
    resultSetConstant (resultWord (Nat.le_refl capacity) .work1) 0
      (Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth bounded
        fits table (Inversion.Normal.Readout.seeded modulus capacity seedWithin
          input numerator flags, (address, 0))) =
      (Inversion.Normal.Readout.seeded modulus capacity seedWithin
        input numerator flags, (address, 0)) := by
  apply resultSetConstant_eq_of_readouts (encoding_surjective capacity)
    (resultWord (Nat.le_refl capacity) .work1) (resultWord_distinct (Nat.le_refl capacity) .work1)
  · intro index
    exact (Query.seeded_source_zero (Nat.le_refl capacity) modulus seedWithin
      input numerator flags address index).trans (Nat.zero_testBit index.val).symm
  · intro observed outside
    exact (Query.loadedState_observed (Nat.le_refl capacity) stream .work1
      highRemaining lowWidth bounded fits table _ observed outside).symm

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # Original full source and target words through a real load and its true body preparation. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

lemma prepared_loaded_source_value (capacity : Nat) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (initial : Raw capacity)
    (zero : ∀ index, ((resultWord (Nat.le_refl capacity) .work1).bit index).get initial = false) :
    WordPort.work1.value
      (Query.Sparse.Sequence.preparedPoint stream (highRemaining + lowWidth) bounded
        (Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
          bounded fits table initial)) =
      Query.selectedWord stream highRemaining lowWidth bounded table initial := by
  let loaded := Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
    bounded fits table initial
  refine (prepared_port_value capacity stream .work1 (highRemaining + lowWidth)
    bounded loaded).trans ?_
  apply Fin.ext
  have low := Query.loadedState_value (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
    bounded fits table initial zero
  have whole := Query.Sparse.Source.Word.fieldValue_eq_full capacity .work1 loaded.1
    (WordPort.work1.value loaded.1).isLt
  exact whole.symm.trans (congrArg Fin.val low)

lemma prepared_loaded_target_value (capacity : Nat) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (initial : Raw capacity) (target : WordPort) (different : .work1 ≠ target) :
    target.value
      (Query.Sparse.Sequence.preparedPoint stream (highRemaining + lowWidth) bounded
        (Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
          bounded fits table initial)) = target.value initial.1 :=
  (prepared_port_value capacity stream target (highRemaining + lowWidth) bounded _).trans
    (Query.loadedState_otherWord (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
      bounded fits table initial target different)

lemma seeded_assignment_bound (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (inputBound : input.val < modulus) (numeratorBound : numerator.val < modulus)
    (occurrence : Fin 6) :
    ((QueryColumns.assignment occurrence).target.value
      (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags)).val <
        modulus := by
  unfold QueryColumns.assignment
  split_ifs
  · exact (congrArg Fin.val (Inversion.Normal.Readout.seeded_work2 modulus capacity within
      input numerator flags)).trans_lt inputBound
  · exact (congrArg Fin.val (Inversion.Normal.Readout.seeded_numerator modulus capacity within
      input numerator flags)).trans_lt numeratorBound

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
