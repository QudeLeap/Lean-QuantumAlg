/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.ConstantWord.Circuit
import all QuantumAlg.Components.Classical.Model.BitWord.Execution

/-!
# Paid first-one extraction of the binary size of a stored unsigned word

Every original bit is copied by one real native instruction. Three further
native bit instructions compute its first-one predicate and restore the
found bit before branching. Only that actual predicate selects a fixed
literal tag loader. Source values never construct a Circuit. Actual clears
initialize the output and found cells and clean both supplied scratch bits.
-/

namespace QuantumAlg.ClassicalRoutines.BitWidth.Size

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

abbrev wordWidth (capacity : Nat) := capacity + 1
abbrev tagWidth (capacity : Nat) := (wordWidth capacity).size

def readWord {width : Nat} (word : CWriteRef ctx (.unsignedWord width)) :
    CInputRef ctx (.unsignedWord width) := .storage word.toCStorageRef

def readBit (bit : CWriteRef ctx .bit) : CInputRef ctx .bit := .storage bit.toCStorageRef

def clearWordOp {width : Nat} (word : CWriteRef ctx (.unsignedWord width)) :
    ClassicalOp (.product (.unsignedWord width) (.unsignedWord width))
      (.unsignedWord width) ctx ctx :=
  .wordBinary .bitXor width ctx (.product (readWord word) (readWord word)) word

def clearBitOp (bit : CWriteRef ctx .bit) :
    ClassicalOp (.product .bit .bit) .bit ctx ctx :=
  .bit .xor ctx (.product (readBit bit) (readBit bit)) bit

def copyOp (capacity : Nat) (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (flag : CWriteRef ctx .bit) (position : Fin (wordWidth capacity)) :
    ClassicalOp .bit .bit ctx ctx :=
  .bit .copy ctx (.wordBitGet input position) flag

def invertFoundOp (found : CWriteRef ctx .bit) : ClassicalOp .bit .bit ctx ctx :=
  .bit .not ctx (readBit found) found

def eligibleOp (found flag : CWriteRef ctx .bit) :
    ClassicalOp (.product .bit .bit) .bit ctx ctx :=
  .bit .and ctx (.product (readBit flag) (readBit found)) flag

def markOp (found flag : CWriteRef ctx .bit) : ClassicalOp .bit .bit ctx ctx :=
  .bit .copy ctx (readBit flag) found

/-- Temporarily invert found, compute the predicate, and actually restore found. -/
def predicate (found flag : CWriteRef ctx .bit) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (invertFoundOp found))
    (.seq (BitWord.instruction (execution := model) (eligibleOp found flag))
      (BitWord.instruction (execution := model) (invertFoundOp found)))

/-- The one actual first-one arm loads its static index and then really writes found. -/
def selected (capacity : Nat) (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity)))
    (found flag : CWriteRef ctx .bit) (position : Fin (wordWidth capacity)) :
    Circuit model ctx ctx :=
  .seq (ConstantWord.circuit (model := model) tag (wordWidth capacity - position.val))
    (BitWord.instruction (execution := model) (markOp found flag))

def conditional (capacity : Nat) (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity)))
    (found flag : CWriteRef ctx .bit) (position : Fin (wordWidth capacity)) :
    Circuit model ctx ctx :=
  .ifBit (readBit flag) (selected capacity tag found flag position) (.id ctx)

def round (capacity : Nat) (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity)))
    (found flag : CWriteRef ctx .bit) (position : Fin (wordWidth capacity)) :
    Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (copyOp capacity input flag position))
    (.seq (predicate found flag) (conditional capacity tag found flag position))

def fold (capacity : Nat) (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity)))
    (found flag : CWriteRef ctx .bit) : List (Fin (wordWidth capacity)) → Circuit model ctx ctx
  | [] => .id ctx
  | position :: rest =>
      .seq (round capacity input tag found flag position) (fold capacity input tag found flag rest)

def cleanup (found flag : CWriteRef ctx .bit) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (clearBitOp found))
    (BitWord.instruction (execution := model) (clearBitOp flag))

/-- The output is genuinely cleared, all original positions are read, and both bits are cleared. -/
def circuit (capacity : Nat) (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity)))
    (found flag : CWriteRef ctx .bit) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (clearWordOp tag))
    (.seq (BitWord.instruction (execution := model) (clearBitOp found))
      (.seq (fold capacity input tag found flag (List.finRange (wordWidth capacity)))
        (cleanup found flag)))

end

end QuantumAlg.ClassicalRoutines.BitWidth.Size
