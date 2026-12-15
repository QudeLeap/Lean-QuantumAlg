/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Reflection.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Controlled
import all QuantumAlg.Primitives.MAU.Addition.TTK.Placement

/-!
# The original paid runtime modulus and the complete original point X operand

Only the existing full p word and full-capacity Work2 are selected. Their
original positions determine the complete placement; all saved history,
padding, other point words and workspace flags remain in its complement.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace RuntimeReflection.Physical
noncomputable section

open EncodedBit BinaryLabelEncoding
open QuantumAlg.MAU.Addition

/-- Physical most-significant-first positions of the same already loaded quantum modulus. -/
def modulusWord (w : Nat) :
    EncodedBit.Word (RuntimeWorkspace.prefixEncoding w (w + 1)) (w + 1) :=
  ⟨fun index => RuntimeInput.modulusBit w (w + 1) index.rev⟩

/-- Physical most-significant-first positions of the entire original X payload. -/
def targetWord (w : Nat) :
    EncodedBit.Word (RuntimeWorkspace.prefixEncoding w (w + 1)) (w + 1) :=
  ⟨fun index => RuntimeControlled.frameBit w (w + 1)
    (WordPort.work2.bit (w + 1) index.rev)⟩

lemma modulus_distinct (w : Nat) :
    Function.Injective (fun index => ((modulusWord w).bit index).wire) := by
  intro first second same
  exact Fin.rev_inj.mp (RuntimeInput.modulusWord_distinct w (w + 1) same)

lemma target_distinct (w : Nat) :
    Function.Injective (fun index => ((targetWord w).bit index).wire) := by
  intro first second same
  have values := congrArg Fin.val same
  change (RuntimeWorkspace.encoding w).width +
      (WordPort.work2.bit (w + 1) first.rev).wire.val =
    (RuntimeWorkspace.encoding w).width +
      (WordPort.work2.bit (w + 1) second.rev).wire.val at values
  exact Fin.rev_inj.mp (WordPort.bit_index_injective (w + 1) .work2
    (Fin.ext (Nat.add_left_cancel values)))

lemma words_separate (w : Nat) (first second : Fin (w + 1)) :
    ((modulusWord w).bit first).wire ≠ ((targetWord w).bit second).wire := by
  intro same
  have values := congrArg Fin.val same
  change (RuntimeInput.modulusBit w (w + 1) first.rev).wire.val =
    (RuntimeWorkspace.encoding w).width +
      (WordPort.work2.bit (w + 1) second.rev).wire.val at values
  rw [RuntimeInput.modulusBit_wire] at values
  have size := RuntimeWorkspace.encoding_width w
  unfold RuntimeWorkspace.widthBudget at size
  omega

/-- The actual two operands are existing systems, without an extra p or target allocation. -/
def words (w : Nat) : TTK.WordPlacement (RuntimeWorkspace.prefixEncoding w (w + 1)) (w + 1) where
  addend := modulusWord w
  target := targetWord w
  addendDistinct := modulus_distinct w
  targetDistinct := target_distinct w
  separate := words_separate w
  onto := RuntimeNative.target_total w (w + 1)

def subsystem (w : Nat) := (words w).subsystem

lemma source_total (w : Nat) : Function.Surjective (TTK.encoding (w + 1)).encode :=
  TTK.WordPlacement.source_onto

abbrev Rest (w : Nat) := Fin (2 ^ (subsystem w).complementWidth)

def restEncoding (w : Nat) : BinaryLabelEncoding (Rest w) :=
  .finIdentity (subsystem w).complementWidth

/-- Every unselected original bit belongs to the complete unchanged physical complement. -/
def layout (w : Nat) :=
  (subsystem w).full (source_total w) (RuntimeNative.target_total w (w + 1))

lemma modulus_reads (w : Nat) (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1))
    (index : Fin (w + 1)) :
    ((modulusWord w).bit index).get state = (BitVec.ofFin state.1.1).getMsbD index.val := by
  change (RuntimeInput.modulusBit w (w + 1) index.rev).get state = _
  rw [RuntimeInput.modulusBit_get, ← TTK.WordPlacement.fin_bit_get]
  change state.1.1.val.testBit index.rev.val =
    state.1.1.val.testBit ((w + 1) - 1 - index.val)
  rw [Fin.val_rev]
  exact congrArg (Nat.testBit state.1.1.val) (by omega)

lemma target_reads (w : Nat) (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1))
    (index : Fin (w + 1)) :
    ((targetWord w).bit index).get state =
      (BitVec.ofFin (Frame.work2 state.2)).getMsbD index.val := by
  change (WordPort.work2.bit (w + 1) index.rev).get state.2 = _
  rw [WordPort.bit_get, ← TTK.WordPlacement.fin_bit_get]
  change (Frame.work2 state.2).val.testBit index.rev.val =
    (Frame.work2 state.2).val.testBit ((w + 1) - 1 - index.val)
  rw [Fin.val_rev]
  exact congrArg (Nat.testBit (Frame.work2 state.2).val) (by omega)

/-- The paired modulus is the entire same original quantum word, with no classicality premise. -/
lemma grouping_modulus (w : Nat) (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    ((layout w).grouping state).1.1 = state.1.1 := by
  have actual := (words w).grouped_addend state (BitVec.ofFin state.1.1) (modulus_reads w state)
  exact congrArg BitVec.toFin actual

/-- The paired target is the entire original capacity word, including its original highest bit. -/
lemma grouping_target (w : Nat) (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    ((layout w).grouping state).1.2 = Frame.work2 state.2 := by
  have actual := (words w).grouped_target state (BitVec.ofFin (Frame.work2 state.2))
    (target_reads w state)
  exact congrArg BitVec.toFin actual

end
end RuntimeReflection.Physical
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
