/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Unlookup
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction
import all QuantumAlg.Util.Nat.FixedWidth
import Batteries.Data.BitVec.Lemmas

/-!
# Native affine-coordinate loading on the complete capacity bank

The two fixed coordinate words select actual X gates on the original X and
Y positions. All selected gates occupy one independent layer, and every
other physical position retains its input. The complete point capacity and
window suffix remain present, including the zero-capacity case.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization

noncomputable section

open EncodedBit

/-- Original full X followed by original full Y, in numerical little-endian order. -/
def word (capacity : Nat) : EncodedBit.Word (encoding capacity) (capacity + capacity) :=
  ⟨Fin.append (resultWord (Nat.le_refl capacity) .work2).bit
    (resultWord (Nat.le_refl capacity) .numerator).bit⟩

private lemma words_separate (capacity : Nat) (first second : Fin capacity) :
    ((resultWord (Nat.le_refl capacity) .work2).bit first).wire ≠
      ((resultWord (Nat.le_refl capacity) .numerator).bit second).wire := by
  intro same
  apply WordPort.fieldBit_ports_disjoint (Nat.le_refl capacity) .work2 .numerator
    (by decide) first second
  apply Fin.ext
  exact congrArg (fun wire : Fin (encoding capacity).width => wire.val) same

lemma word_distinct (capacity : Nat) :
    Function.Injective (fun index => ((word capacity).bit index).wire) := by
  intro left right
  refine Fin.addCases (fun left => ?_) (fun left => ?_) left
  · refine Fin.addCases (fun right => ?_) (fun right => ?_) right
    · intro same
      simp only [word, Fin.append_left] at same
      exact congrArg (Fin.castAdd capacity)
        (resultWord_distinct (Nat.le_refl capacity) .work2 same)
    · intro same
      simp only [word, Fin.append_left, Fin.append_right] at same
      exact False.elim (words_separate capacity left right same)
  · refine Fin.addCases (fun right => ?_) (fun right => ?_) right
    · intro same
      simp only [word, Fin.append_left, Fin.append_right] at same
      exact False.elim (words_separate capacity right left same.symm)
    · intro same
      simp only [word, Fin.append_right] at same
      exact congrArg (Fin.natAdd capacity)
        (resultWord_distinct (Nat.le_refl capacity) .numerator same)

/-- Concatenation follows the same numerical order as the two physical words. -/
def constant {capacity : Nat} (x y : Fin (2 ^ capacity)) :
    Fin (2 ^ (capacity + capacity)) :=
  (BitVec.ofFin y ++ BitVec.ofFin x).toFin

lemma constant_bit_left {capacity : Nat} (x y : Fin (2 ^ capacity)) (index : Fin capacity) :
    (constant x y).val.testBit (index.castAdd capacity).val = x.val.testBit index.val := by
  change (BitVec.ofFin y ++ BitVec.ofFin x).getLsbD index.val = _
  rw [BitVec.getLsbD_append, ite_eq_left index.isLt, BitVec.getLsbD_ofFin]

lemma constant_bit_right {capacity : Nat} (x y : Fin (2 ^ capacity)) (index : Fin capacity) :
    (constant x y).val.testBit (index.natAdd capacity).val = y.val.testBit index.val := by
  change (BitVec.ofFin y ++ BitVec.ofFin x).getLsbD (capacity + index.val) = _
  rw [BitVec.getLsbD_append, ite_eq_right (by omega : ¬capacity + index.val < capacity)]
  simp only [Nat.add_sub_cancel_left, BitVec.getLsbD_ofFin]

def step {capacity : Nat} (x y : Fin (2 ^ capacity)) : Raw capacity → Raw capacity :=
  Word.xorConstantStep (word capacity) (constant x y)

/-- Every selected original X gate is executed in its one physical independent layer. -/
def program {capacity : Nat} (x y : Fin (2 ^ capacity)) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum :=
  EncodedBit.WindowLookup.wordXProgram (QubitLayout.canonical _) .empty (word capacity)
    (word_distinct capacity) (constant x y)

lemma program_realizes {capacity : Nat} (x y : Fin (2 ^ capacity))
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding capacity) (program x y) environment (step x y) :=
  EncodedBit.WindowLookup.wordXProgram_realizes _ _ _ _ _ environment

lemma step_x_bit {capacity : Nat} (x y : Fin (2 ^ capacity)) (state : Raw capacity)
    (index : Fin capacity) :
    (Frame.work2 (step x y state).1).val.testBit index.val =
      ((Frame.work2 state.1).val.testBit index.val ^^ x.val.testBit index.val) := by
  have actual := Word.xorConstantStep_get_target (word capacity) (constant x y)
    (index.castAdd capacity) (fun other different same => different (word_distinct capacity same))
    state
  rw [constant_bit_left] at actual
  simpa only [step, word, Fin.append_left, resultWord, pointBit_get,
    WordPort.fieldBit_full, WordPort.bit_get, WordPort.value] using actual

lemma step_y_bit {capacity : Nat} (x y : Fin (2 ^ capacity)) (state : Raw capacity)
    (index : Fin capacity) :
    (Frame.numerator (step x y state).1).val.testBit index.val =
      ((Frame.numerator state.1).val.testBit index.val ^^ y.val.testBit index.val) := by
  have actual := Word.xorConstantStep_get_target (word capacity) (constant x y)
    (index.natAdd capacity) (fun other different same => different (word_distinct capacity same))
    state
  rw [constant_bit_right] at actual
  simpa only [step, word, Fin.append_right, resultWord, pointBit_get,
    WordPort.fieldBit_full, WordPort.bit_get, WordPort.value] using actual

/-- The real load replaces zero X/Y and does not require any condition on other words. -/
lemma step_coordinates {capacity : Nat} (x y : Fin (2 ^ capacity)) (state : Raw capacity)
    (zeroX : Frame.work2 state.1 = 0) (zeroY : Frame.numerator state.1 = 0) :
    Frame.work2 (step x y state).1 = x ∧ Frame.numerator (step x y state).1 = y := by
  constructor
  · apply Nat.FixedWidth.word_eq_of_testBit_eq
    intro index
    rw [step_x_bit, zeroX]
    simp
  · apply Nat.FixedWidth.word_eq_of_testBit_eq
    intro index
    rw [step_y_bit, zeroY]
    simp

/-- All non-coordinate positions retain their complete original values. -/
lemma step_other {capacity : Nat} (x y : Fin (2 ^ capacity)) (state : Raw capacity)
    (observed : EncodedBit (encoding capacity))
    (outsideX : ∀ index,
      ((resultWord (Nat.le_refl capacity) .work2).bit index).wire ≠ observed.wire)
    (outsideY : ∀ index,
      ((resultWord (Nat.le_refl capacity) .numerator).bit index).wire ≠ observed.wire) :
    observed.get (step x y state) = observed.get state := by
  apply Word.xorConstantStep_get_observed_of_target_ne (word capacity) (constant x y) observed
  intro index
  refine Fin.addCases (fun index => ?_) (fun index => ?_) index
  · simpa only [word, Fin.append_left] using outsideX index
  · simpa only [word, Fin.append_right] using outsideY index

lemma program_eventTrace {capacity : Nat} (x y : Fin (2 ^ capacity)) :
    (program x y).eventTrace =
      List.replicate (Word.constantOneIndices (constant x y)).length (.gate .singleQubit) :=
  EncodedBit.WindowLookup.wordXProgram_eventTrace _ _ _ _ _

lemma program_native_counts {capacity : Nat} (x y : Fin (2 ^ capacity)) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty)
      (.gate .toffoli) (program x y).eventCost = 0 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty)
        (.gate .cnot) (program x y).eventCost = 0 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty)
        (.gate .singleQubit) (program x y).eventCost ≤ capacity + capacity := by
  simp only [← UnitaryCircuit.ofList_eventTrace_eq_eventCost (program x y), program_eventTrace]
  simp only [ResourcePool.ofList_replicate, ResourcePool.count_scale,
    ResourcePool.count_singleton]
  have differentTF : (Resource.Event.gate .singleQubit :
      Resource.Event (.quantum AlgorithmGate.model .empty)) ≠ .gate .toffoli := by decide
  have differentCX : (Resource.Event.gate .singleQubit :
      Resource.Event (.quantum AlgorithmGate.model .empty)) ≠ .gate .cnot := by decide
  simp only [ite_eq_right differentTF, ite_eq_right differentCX, ite_true, Nat.mul_zero,
    Nat.mul_one, true_and]
  exact Word.constantOneIndices_length_le (constant x y)

lemma program_quantumTime_le {capacity : Nat} (x y : Fin (2 ^ capacity)) :
    (program x y).evaluatedEventDepth Resource.Event.quantumDuration ≤ 1 :=
  EncodedBit.WindowLookup.wordXProgram_quantumTime_le _ _ _ _ _

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization
