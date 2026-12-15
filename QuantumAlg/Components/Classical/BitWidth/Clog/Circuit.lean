/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.ConstantWord.Circuit
import all QuantumAlg.Components.Classical.Model.BitWord.Execution

/-!
# A fixed-capacity runtime ceiling-logarithm circuit

The input value is read from its actual word reference. For every statically
selected exponent below the word width, a native loader materializes its power
of two, a native comparison tests that threshold against the input, and one
stored-bit conditional selects a native increment. No input value selects code.
The two supplied writable words and comparison bit are real caller storage.
-/

namespace QuantumAlg.ClassicalRoutines.BitWidth.Clog

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Read the complete supplied writable word as an ordinary machine operand. -/
def wordRead (output : CWriteRef ctx (.unsignedWord width)) :
    CInputRef ctx (.unsignedWord width) := .storage output.toCStorageRef

/-- Read the actual stored result of the native comparison. -/
def bitRead (flag : CWriteRef ctx .bit) : CInputRef ctx .bit :=
  .storage flag.toCStorageRef

/-- The existing fixed-width increment reads and updates the actual result cell. -/
def incrementOp (output : CWriteRef ctx (.unsignedWord width)) :
    ClassicalOp (.unsignedWord width) (.unsignedWord width) ctx ctx :=
  .wordUnary .increment width ctx (wordRead output) output

/-- Compare the loaded threshold with the supplied runtime input word. -/
def comparisonOp (input : CInputRef ctx (.unsignedWord width))
    (threshold : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit) :
    ClassicalOp (.product (.unsignedWord width) (.unsignedWord width)) .bit ctx ctx :=
  .wordBinary .lessThan width ctx (.product (wordRead threshold) input) flag

/-- Both increment arms are fixed syntax; the actual comparison bit selects one. -/
def conditional (output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit) :
    Circuit model ctx ctx :=
  .ifBit (bitRead flag) (BitWord.instruction (execution := model) (incrementOp output)) (.id ctx)

/-- Charge the native comparison before selecting the actual increment arm. -/
def compareAndIncrement (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit) :
    Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (comparisonOp input threshold flag))
    (conditional output flag)

/-- One structural threshold uses a real constant loader, comparison, and selected increment. -/
def round (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (exponent : Nat) : Circuit model ctx ctx :=
  .seq (ConstantWord.circuit (model := model) threshold (2 ^ exponent))
    (compareAndIncrement input threshold output flag)

/-- Sequential syntax contains only the supplied statically fixed exponent list. -/
def fold (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit) :
    List Nat → Circuit model ctx ctx
  | [] => .id ctx
  | exponent :: rest =>
      .seq (round input threshold output flag exponent) (fold input threshold output flag rest)

/-- A public capacity supplies one extra input bit, including the upper endpoint. -/
def circuit (capacity : Nat) (input : CInputRef ctx (.unsignedWord (capacity + 1)))
    (threshold output : CWriteRef ctx (.unsignedWord (capacity + 1)))
    (flag : CWriteRef ctx .bit) : Circuit model ctx ctx :=
  .seq (ConstantWord.circuit (model := model) output 0)
    (fold input threshold output flag (List.range (capacity + 1)))

end

end QuantumAlg.ClassicalRoutines.BitWidth.Clog
