/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Unlookup
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports.Field
import all QuantumAlg.Components.Encoded.BitGates.Word.ConstantXor
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber
import all QuantumAlg.Components.Encoded.BitGates.BinaryLabelEncoding

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization
import all QuantumAlg.Components.Gates.ClassicalMask.WordPair
import all QuantumAlg.Components.Encoded.BitGates.QubitPrimitive
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber.Set
import all QuantumAlg.Components.Encoded.BitGates.StateEquality
import all QuantumAlg.Components.Encoded.BitGates.BitEquality

/-!
# Coordinate fields in a complete prefixed window encoding

The two source words occupy only the low field positions of X and Y. Their
width is independent of the physical point capacity. Prepending an arbitrary
binary encoding retains its complete value, and every untargeted capacity,
padding, control and address position retains its original value as well.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization

namespace Fields

open EncodedBit EncodedBit.WindowLookup

noncomputable section

variable {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)

/-- The original low X field followed by the original low Y field. -/
def word : EncodedBit.Word (encoding capacity) (fieldWidth + fieldWidth) :=
  ⟨Fin.append (resultWord within .work2).bit (resultWord within .numerator).bit⟩

private lemma words_separate (first second : Fin fieldWidth) :
    ((resultWord within .work2).bit first).wire ≠
      ((resultWord within .numerator).bit second).wire := by
  intro same
  apply WordPort.fieldBit_ports_disjoint within .work2 .numerator (by decide) first second
  apply Fin.ext
  exact congrArg (fun wire : Fin (encoding capacity).width => wire.val) same

lemma word_distinct : Function.Injective fun index => ((word within).bit index).wire := by
  intro left right
  refine Fin.addCases (fun left => ?_) (fun left => ?_) left
  · refine Fin.addCases (fun right => ?_) (fun right => ?_) right
    · intro same
      simp only [word, Fin.append_left] at same
      exact congrArg (Fin.castAdd fieldWidth) (resultWord_distinct within .work2 same)
    · intro same
      simp only [word, Fin.append_left, Fin.append_right] at same
      exact False.elim (words_separate within left right same)
  · refine Fin.addCases (fun right => ?_) (fun right => ?_) right
    · intro same
      simp only [word, Fin.append_left, Fin.append_right] at same
      exact False.elim (words_separate within right left same.symm)
    · intro same
      simp only [word, Fin.append_right] at same
      exact congrArg (Fin.natAdd fieldWidth) (resultWord_distinct within .numerator same)

lemma word_full (capacity : Nat) :
    word (Nat.le_refl capacity) = Initialization.word capacity := rfl

/-- This is the label action of the native word used by the paid two-source loader. -/
def step (x y : Fin (2 ^ fieldWidth)) : Raw capacity → Raw capacity :=
  Word.xorConstantStep (word within) (Gate.ClassicalMask.WordPair.constant x y)

lemma step_other (x y : Fin (2 ^ fieldWidth)) (state : Raw capacity)
    (observed : EncodedBit (encoding capacity))
    (outsideX : ∀ index, ((resultWord within .work2).bit index).wire ≠ observed.wire)
    (outsideY : ∀ index, ((resultWord within .numerator).bit index).wire ≠ observed.wire) :
    observed.get (step within x y state) = observed.get state := by
  apply Word.xorConstantStep_get_observed_of_target_ne (word within)
    (Gate.ClassicalMask.WordPair.constant x y) observed
  intro index
  refine Fin.addCases (fun index => ?_) (fun index => ?_) index
  · simpa only [word, Fin.append_left] using outsideX index
  · simpa only [word, Fin.append_right] using outsideY index

lemma step_x (x y : Fin (2 ^ fieldWidth)) (state : Raw capacity) (index : Fin fieldWidth) :
    ((resultWord within .work2).bit index).get (step within x y state) =
      (((resultWord within .work2).bit index).get state ^^ x.val.testBit index.val) := by
  have actual := Word.xorConstantStep_get_target (word within)
    (Gate.ClassicalMask.WordPair.constant x y) (index.castAdd fieldWidth)
    (fun other different same => different (word_distinct within same)) state
  simpa only [step, word, Fin.append_left,
    Gate.ClassicalMask.WordPair.constant_bit_left] using actual

lemma step_y (x y : Fin (2 ^ fieldWidth)) (state : Raw capacity) (index : Fin fieldWidth) :
    ((resultWord within .numerator).bit index).get (step within x y state) =
      (((resultWord within .numerator).bit index).get state ^^ y.val.testBit index.val) := by
  have actual := Word.xorConstantStep_get_target (word within)
    (Gate.ClassicalMask.WordPair.constant x y) (index.natAdd fieldWidth)
    (fun other different same => different (word_distinct within same)) state
  simpa only [step, word, Fin.append_right,
    Gate.ClassicalMask.WordPair.constant_bit_right] using actual

/-- Zero target fields are filled while all other positions keep their actual input values. -/
lemma step_eq_setWords (x y : Fin (2 ^ fieldWidth)) (state : Raw capacity)
    (zeroX : ∀ index, ((resultWord within .work2).bit index).get state = false)
    (zeroY : ∀ index, ((resultWord within .numerator).bit index).get state = false) :
    step within x y state = resultSetConstant (resultWord within .work2) x
      (resultSetConstant (resultWord within .numerator) y state) := by
  apply state_eq_of_get_eq (encoding_surjective capacity)
  intro observed
  by_cases inX : ∃ index, ((resultWord within .work2).bit index).wire = observed.wire
  · obtain ⟨index, same⟩ := inX
    rw [← eq_of_wire_eq ((resultWord within .work2).bit index) observed same]
    rw [step_x, zeroX, Bool.false_xor]
    exact (resultSetConstant_get (resultWord within .work2) (resultWord_distinct within .work2)
      x (resultSetConstant (resultWord within .numerator) y state) index).symm
  · have outsideX : ∀ index, ((resultWord within .work2).bit index).wire ≠ observed.wire :=
      fun index same => inX ⟨index, same⟩
    by_cases inY : ∃ index, ((resultWord within .numerator).bit index).wire = observed.wire
    · obtain ⟨index, same⟩ := inY
      rw [← eq_of_wire_eq ((resultWord within .numerator).bit index) observed same]
      rw [step_y, zeroY, Bool.false_xor]
      exact ((resultSetConstant_observed (resultWord within .work2) x
        ((resultWord within .numerator).bit index)
        (fun other => words_separate within other index)
        (resultSetConstant (resultWord within .numerator) y state)).trans
          (resultSetConstant_get (resultWord within .numerator)
            (resultWord_distinct within .numerator) y state index)).symm
    · have outsideY : ∀ index,
          ((resultWord within .numerator).bit index).wire ≠ observed.wire :=
        fun index same => inY ⟨index, same⟩
      exact (step_other within x y state observed outsideX outsideY).trans
        ((resultSetConstant_observed (resultWord within .work2) x observed outsideX
          (resultSetConstant (resultWord within .numerator) y state)).trans
            (resultSetConstant_observed (resultWord within .numerator) y observed
              outsideY state)).symm

variable {Prefix : Type} (leadingEncoding : BinaryLabelEncoding Prefix)

/-- Physical low-coordinate positions following the complete existing prefix. -/
def prefixedWord :
    EncodedBit.Word (.prod leadingEncoding (encoding capacity)) (fieldWidth + fieldWidth) :=
  ⟨fun index => BinaryLabelEncoding.prodRightBit leadingEncoding (encoding capacity)
    ((word within).bit index)⟩

lemma prefixedWord_distinct :
    Function.Injective fun index => ((prefixedWord within leadingEncoding).bit index).wire := by
  intro first second same
  apply word_distinct within
  apply Fin.ext
  have positions := congrArg Fin.val same
  change leadingEncoding.width + ((word within).bit first).wire.val =
    leadingEncoding.width + ((word within).bit second).wire.val at positions
  exact Nat.add_left_cancel positions

/-- The actual complete native mask fixes the entire prefix and applies only the low-field Xs. -/
lemma prefixed_step (x y : Fin (2 ^ fieldWidth)) (state : Prefix × Raw capacity) :
    Word.xorConstantStep (prefixedWord within leadingEncoding)
      (Gate.ClassicalMask.WordPair.constant x y)
        state = (state.1, step within x y state.2) := by
  have gates : Word.xorConstantGates (prefixedWord within leadingEncoding)
      (Gate.ClassicalMask.WordPair.constant x y) =
      (Word.xorConstantGates (word within) (Gate.ClassicalMask.WordPair.constant x y)).map
        (GateSpec.prodRight leadingEncoding) := by
    simp only [Word.xorConstantGates, List.map_map]
    rfl
  unfold Word.xorConstantStep
  rw [gates]
  exact GateSpec.stepList_prodRight leadingEncoding _ state

end

end Fields

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization
