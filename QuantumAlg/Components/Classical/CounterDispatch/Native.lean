/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Model.BitWord.Execution

/-!
# Actual fixed-context native leaves for finite dispatch

The allocation index is supplied to the existing classical constructor.
There is no cast between two Circuit types and no change to the operation,
its output path, interpreter, actual events or operand references.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch.Native

noncomputable section

open Execution

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {input output : CShape} {allowAllocation : Bool}

/-- Construct the original selected native operation at its explicit allocation index. -/
def leaf (op : ClassicalOp input output ctx ctx) : Circuit model ctx ctx allowAllocation :=
  .classical (BitWord.selectedApplication (execution := model) op)

lemma leaf_true (op : ClassicalOp input output ctx ctx) :
    leaf (model := model) (allowAllocation := true) op = BitWord.instruction op := rfl

lemma leaf_path (op : ClassicalOp input output ctx ctx) :
    (leaf (model := model) (allowAllocation := allowAllocation) op).Path =
      (BitWord.instruction (execution := model) op).Path := rfl

/-- The output path and complete Store update are the actual old native instruction record. -/
def step (op : ClassicalOp input output ctx ctx) (store : Store ctx) :
    Store ctx × (leaf (model := model) (allowAllocation := allowAllocation) op).Path :=
  BitWord.instructionStep op store

lemma leaf_execute (op : ClassicalOp input output ctx ctx) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (leaf (model := model) (allowAllocation := allowAllocation) op).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        let result := step (model := model) (allowAllocation := allowAllocation) op entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) :=
  BitWord.bitWord_instruction_execute op environment state

lemma leaf_eventTrace (op : ClassicalOp input output ctx ctx)
    (path : (leaf (model := model) (allowAllocation := allowAllocation) op).Path) :
    (leaf (model := model) (allowAllocation := allowAllocation) op).eventTrace path =
      [.classicalOperation (BitWord.selectedCoordinate (execution := model) op.label)] := by
  change (BitWord.instruction (execution := model) op).Path at path
  change (BitWord.instruction (execution := model) op).eventTrace path = _
  exact BitWord.bitWord_instruction_eventTrace op path

end

end QuantumAlg.ClassicalRoutines.CounterDispatch.Native
