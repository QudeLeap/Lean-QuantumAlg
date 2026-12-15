/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.BitWidth.Clog.Circuit
import all QuantumAlg.Components.Classical.ConstantWord.Semantics
import all QuantumAlg.Core.Execution.Classical.Composition.Record

/-!
# Actual caller-store records of runtime ceiling-logarithm computation

Every record follows the same intermediate stores and selected native paths as
the existing interpreter. These definitions are proof-side records, not new
machine operations, callbacks, persistent storage, or a second interpreter.
-/

namespace QuantumAlg.ClassicalRoutines.BitWidth.Clog

open Execution

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- The existing loader's exact store and native paths. -/
def loadStep (output : CWriteRef ctx (.unsignedWord width)) (constant : Nat) :
    Store ctx → Store ctx × (ConstantWord.circuit (model := model) output constant).Path :=
  ConstantWord.foldStep (model := model) output
    (List.ofFn (ConstantWord.constantBits width constant))

/-- The actual increment leaf, with its native output path. -/
def incrementStep (output : CWriteRef ctx (.unsignedWord width)) :
    Store ctx → Store ctx × (BitWord.instruction (execution := model) (incrementOp output)).Path :=
  BitWord.instructionStep (execution := model) (incrementOp output)

/-- Read the genuine comparison bit and retain the selected sum-arm path. -/
def conditionalStep (output : CWriteRef ctx (.unsignedWord width))
    (flag : CWriteRef ctx .bit) (store : Store ctx) :
    Store ctx × (conditional (model := model) output flag).Path :=
  match (store.read (bitRead flag)).toBool with
  | true =>
      let result := incrementStep (model := model) output store
      (result.1, Sum.inl result.2)
  | false => (store, Sum.inr ())

/-- The comparison output is read only after that instruction has really written it. -/
def compareAndIncrementStep (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit) :
    Store ctx → Store ctx ×
      (compareAndIncrement (model := model) input threshold output flag).Path :=
  Circuit.sequenceStoreRecord
    (BitWord.instruction (execution := model) (comparisonOp input threshold flag))
    (conditional (model := model) output flag)
    (BitWord.instructionStep (execution := model) (comparisonOp input threshold flag))
    (conditionalStep (model := model) output flag)

/-- Load, compare and increment on their real chronological intermediate stores. -/
def roundStep (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (exponent : Nat) :
    Store ctx → Store ctx × (round (model := model) input threshold output flag exponent).Path :=
  Circuit.sequenceStoreRecord
    (ConstantWord.circuit (model := model) threshold (2 ^ exponent))
    (compareAndIncrement (model := model) input threshold output flag)
    (loadStep (model := model) threshold (2 ^ exponent))
    (compareAndIncrementStep (model := model) input threshold output flag)

/-- Compose actual round records, including every branch and native result. -/
def foldStep (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit) :
    (exponents : List Nat) → Store ctx →
      Store ctx × (fold (model := model) input threshold output flag exponents).Path
  | [], store => (store, ())
  | exponent :: rest, store =>
      Circuit.sequenceStoreRecord
        (round (model := model) input threshold output flag exponent)
        (fold (model := model) input threshold output flag rest)
        (roundStep (model := model) input threshold output flag exponent)
        (foldStep input threshold output flag rest) store

/-- Initialization is a paid native loader even for zero-valued runtime inputs. -/
def circuitStep (capacity : Nat) (input : CInputRef ctx (.unsignedWord (capacity + 1)))
    (threshold output : CWriteRef ctx (.unsignedWord (capacity + 1)))
    (flag : CWriteRef ctx .bit) :
    Store ctx → Store ctx × (circuit (model := model) capacity input threshold output flag).Path :=
  Circuit.sequenceStoreRecord (ConstantWord.circuit (model := model) output 0)
    (fold (model := model) input threshold output flag (List.range (capacity + 1)))
    (loadStep (model := model) output 0)
    (foldStep (model := model) input threshold output flag (List.range (capacity + 1)))

end

end QuantumAlg.ClassicalRoutines.BitWidth.Clog
