/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.BitWidth.Size.Circuit
import all QuantumAlg.Components.Classical.ConstantWord.Semantics
import all QuantumAlg.Core.Execution.Classical.Composition.Record

/-!
# Actual native store records for paid binary-size extraction

These records follow the chronological stores and exact interpreter paths.
They introduce no machine operation or alternate algorithm implementation.
-/

namespace QuantumAlg.ClassicalRoutines.BitWidth.Size

open Execution

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

def predicateStep (found flag : CWriteRef ctx .bit) :
    Store ctx → Store ctx × (predicate (model := model) found flag).Path :=
  Circuit.sequenceStoreRecord
    (BitWord.instruction (execution := model) (invertFoundOp found))
    ((BitWord.instruction (execution := model) (eligibleOp found flag)).seq
      (BitWord.instruction (execution := model) (invertFoundOp found)))
    (BitWord.instructionStep (execution := model) (invertFoundOp found))
    (Circuit.sequenceStoreRecord
      (BitWord.instruction (execution := model) (eligibleOp found flag))
      (BitWord.instruction (execution := model) (invertFoundOp found))
      (BitWord.instructionStep (execution := model) (eligibleOp found flag))
      (BitWord.instructionStep (execution := model) (invertFoundOp found)))

def selectedStep (capacity : Nat) (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity)))
    (found flag : CWriteRef ctx .bit) (position : Fin (wordWidth capacity)) :
    Store ctx → Store ctx × (selected (model := model) capacity tag found flag position).Path :=
  Circuit.sequenceStoreRecord
    (ConstantWord.circuit (model := model) tag (wordWidth capacity - position.val))
    (BitWord.instruction (execution := model) (markOp found flag))
    (ConstantWord.foldStep (model := model) tag
      (List.ofFn (ConstantWord.constantBits (tagWidth capacity)
        (wordWidth capacity - position.val))))
    (BitWord.instructionStep (execution := model) (markOp found flag))

def conditionalStep (capacity : Nat) (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity)))
    (found flag : CWriteRef ctx .bit) (position : Fin (wordWidth capacity)) (store : Store ctx) :
    Store ctx × (conditional (model := model) capacity tag found flag position).Path :=
  match (store.read (readBit flag)).toBool with
  | false => (store, Sum.inr ())
  | true =>
      let next := selectedStep (model := model) capacity tag found flag position store
      (next.1, Sum.inl next.2)

def roundStep (capacity : Nat) (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity)))
    (found flag : CWriteRef ctx .bit) (position : Fin (wordWidth capacity)) :
    Store ctx → Store ctx × (round (model := model) capacity input tag found flag position).Path :=
  Circuit.sequenceStoreRecord
    (BitWord.instruction (execution := model) (copyOp capacity input flag position))
    ((predicate (model := model) found flag).seq
      (conditional capacity tag found flag position))
    (BitWord.instructionStep (execution := model) (copyOp capacity input flag position))
    (Circuit.sequenceStoreRecord (predicate (model := model) found flag)
      (conditional capacity tag found flag position)
      (predicateStep found flag) (conditionalStep capacity tag found flag position))

def foldStep (capacity : Nat) (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity)))
    (found flag : CWriteRef ctx .bit) :
    (positions : List (Fin (wordWidth capacity))) → Store ctx →
      Store ctx × (fold (model := model) capacity input tag found flag positions).Path
  | [], store => (store, ())
  | position :: rest, store =>
      Circuit.sequenceStoreRecord (round capacity input tag found flag position)
        (fold capacity input tag found flag rest)
        (roundStep (model := model) capacity input tag found flag position)
        (foldStep capacity input tag found flag rest) store

def cleanupStep (found flag : CWriteRef ctx .bit) :
    Store ctx → Store ctx × (cleanup (model := model) found flag).Path :=
  Circuit.sequenceStoreRecord
    (BitWord.instruction (execution := model) (clearBitOp found))
    (BitWord.instruction (execution := model) (clearBitOp flag))
    (BitWord.instructionStep (execution := model) (clearBitOp found))
    (BitWord.instructionStep (execution := model) (clearBitOp flag))

def circuitStep (capacity : Nat) (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity)))
    (found flag : CWriteRef ctx .bit) :
    Store ctx → Store ctx × (circuit (model := model) capacity input tag found flag).Path :=
  Circuit.sequenceStoreRecord
    (BitWord.instruction (execution := model) (clearWordOp tag))
    ((BitWord.instruction (execution := model) (clearBitOp found)).seq
      ((fold capacity input tag found flag (List.finRange (wordWidth capacity))).seq
        (cleanup found flag)))
    (BitWord.instructionStep (execution := model) (clearWordOp tag))
    (Circuit.sequenceStoreRecord
      (BitWord.instruction (execution := model) (clearBitOp found))
      ((fold capacity input tag found flag (List.finRange (wordWidth capacity))).seq
        (cleanup found flag))
      (BitWord.instructionStep (execution := model) (clearBitOp found))
      (Circuit.sequenceStoreRecord
        (fold capacity input tag found flag (List.finRange (wordWidth capacity)))
        (cleanup found flag)
        (foldStep (model := model) capacity input tag found flag
          (List.finRange (wordWidth capacity)))
        (cleanupStep (model := model) found flag)))

end

end QuantumAlg.ClassicalRoutines.BitWidth.Size
