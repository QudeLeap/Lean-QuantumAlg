/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Classical.Model.BitWord.Iteration
import all QuantumAlg.Components.Classical.Model.BitWord.Iteration
import all QuantumAlg.Core.Execution.Store.Read
import all QuantumAlg.Core.Algorithm.ClassicalOp

/-! # Paid suffix words for binary range preparation

Starting from the stored order, a fixed public number of native one-bit
shifts exposes its successive suffixes. A one-bit resize exposes the next
set-bit test. The scan never chooses a program or an operand address from
the mathematical order.
-/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- Read a supplied live word without reconstructing any classical data. -/
def readWord {bits : Nat} (slot : CWriteRef ctx (.unsignedWord bits)) :
    CInputRef ctx (.unsignedWord bits) :=
  .storage slot.toCStorageRef

/-- Seed the scan by copying the actual runtime order into the first suffix word. -/
def loadSuffix (order : CInputRef ctx (.unsignedWord width))
    (suffix : CWriteRef ctx (.unsignedWord width)) :
    ClassicalOp (.unsignedWord width) (.unsignedWord width) ctx ctx :=
  .wordUnary .copy width ctx order suffix

/-- One real shift reads the previous suffix, writing the next suffix. -/
def advanceSuffix (before after : CWriteRef ctx (.unsignedWord width)) :
    ClassicalOp (.unsignedWord width) (.unsignedWord width) ctx ctx :=
  .wordUnary .shiftRight width ctx (readWord before) after

/-- The current low bit is an unsigned one-bit word consumed by a native comparison. -/
def readLowBit (suffix : CWriteRef ctx (.unsignedWord width))
    (bit : CWriteRef ctx (.unsignedWord 1)) :
    ClassicalOp (.unsignedWord width) (.unsignedWord 1) ctx ctx :=
  .wordResize width 1 ctx (readWord suffix) bit

/-- The recorded selector tests the materialized low bit against the supplied one. -/
def setBitFlag (low one : CInputRef ctx (.unsignedWord 1))
    (flag : CWriteRef ctx .bit) :
    ClassicalOp (.product (.unsignedWord 1) (.unsignedWord 1)) .bit ctx ctx :=
  .wordBinary .equal 1 ctx (.product low one) flag

/-- Native copying takes the exact existing order word including all its high bits. -/
lemma loadSuffix_value (order : CInputRef ctx (.unsignedWord width))
    (suffix : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) :
    ((store.applyOp (loadSuffix order suffix)).read (readWord suffix)).toNat =
      (store.read order).toNat := by
  have read := congrArg CShape.Value.toNat (Store.read_applyOp_output store
    (loadSuffix order suffix))
  simpa only [loadSuffix, ClassicalOp.outputRef, ClassicalOp.inputRef, readWord,
    ClassicalOp.eval_wordUnary, Resource.WordUnaryOpcode.eval] using read

/-- Each recorded suffix is the previous exact word divided by two. -/
lemma advanceSuffix_value (before after : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) :
    ((store.applyOp (advanceSuffix before after)).read (readWord after)).toNat =
      (store.read (readWord before)).toNat / 2 := by
  have read := congrArg CShape.Value.toNat (Store.read_applyOp_output store
    (advanceSuffix before after))
  have fits := lt_of_le_of_lt (Nat.div_le_self (store.read (readWord before)).toNat 2)
    (store.read (readWord before)).toNat_lt
  have shifted : ((store.applyOp (advanceSuffix before after)).read (readWord after)).toNat =
      ((store.read (readWord before)).toNat / 2) % 2 ^ width := by
    simpa only [advanceSuffix, ClassicalOp.outputRef, ClassicalOp.inputRef, readWord,
      ClassicalOp.eval_wordUnary, Resource.WordUnaryOpcode.eval, CShape.wordShiftRight,
      CShape.wordOfNat_val, CShape.wordModulus] using read
  exact shifted.trans (Nat.mod_eq_of_lt fits)

/-- Exact low-bit extraction even when the runtime order is zero. -/
lemma readLowBit_value (suffix : CWriteRef ctx (.unsignedWord width))
    (bit : CWriteRef ctx (.unsignedWord 1)) (store : Store ctx) :
    ((store.applyOp (readLowBit suffix bit)).read (readWord bit)).toNat =
      (store.read (readWord suffix)).toNat % 2 := by
  have read := congrArg CShape.Value.toNat (Store.read_applyOp_output store (readLowBit suffix bit))
  simpa only [readLowBit, ClassicalOp.outputRef, ClassicalOp.inputRef, readWord,
    ClassicalOp.eval_wordResize_toNat, CShape.wordModulus, Nat.pow_one] using read

variable {model : ExecutionModel} [BitWord.Selected model]
  {stateCtx : RuntimeCtx model.kind} {capacity slots : Nat}

/-- Store the calculated words in fixed indexed positions in ascending bit order. -/
def suffixSteps (suffix : Fin (slots + 1) → CWriteRef stateCtx (.unsignedWord capacity))
    (count : Nat) (fits : count ≤ slots) (allowAllocation : Bool := true) :
    Circuit model stateCtx stateCtx allowAllocation :=
  match count, fits with
  | 0, _ => Circuit.id (model := model) (allowAllocation := allowAllocation) stateCtx
  | count + 1, fits =>
      (suffixSteps suffix count (by omega) allowAllocation).seq
        (BitWord.instruction (execution := model)
          (advanceSuffix (suffix ⟨count, by omega⟩) (suffix ⟨count + 1, by omega⟩))
          allowAllocation)

/-- One copy takes the actual order into the fixed scan. -/
def suffixScan (order : CInputRef stateCtx (.unsignedWord capacity))
    (suffix : Fin (slots + 1) → CWriteRef stateCtx (.unsignedWord capacity))
    (allowAllocation : Bool := true) :
    Circuit model stateCtx stateCtx allowAllocation :=
  (BitWord.instruction (execution := model) (loadSuffix order (suffix 0)) allowAllocation).seq
    (suffixSteps (allowAllocation := allowAllocation) suffix slots le_rfl)

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
