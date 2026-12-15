/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Construction
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Step
import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Both stored arms of the native total GCD schedule -/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.GCD

open scoped BigOperators

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

private lemma bitSum (arms : CShape.Value .bit → Nat) :
    (∑ value : CShape.Value .bit, arms value) = arms (.bit false) + arms (.bit true) := by
  let equivalent : Bool ≃ CShape.Value .bit :=
    { toFun := CShape.Value.bit
      invFun := CShape.Value.toBool
      left_inv := by intro value; rfl
      right_inv := by intro value; cases value; rfl }
  calc
    _ = ∑ value : Bool, arms (.bit value) := (equivalent.sum_comp arms).symm
    _ = _ := by simp only [Fintype.sum_bool, Nat.add_comm]

private lemma guardedRemainder_size (first second : CWriteRef ctx (.unsignedWord width))
    (zero : CInputRef ctx (.unsignedWord width)) (active : CWriteRef ctx .bit) :
    (guardedRemainder (model := model) first second zero active).size = 12 := by
  rw [guardedRemainder, Circuit.circuit_ifBit_size]
  rfl

private lemma scheduledBody_size (input : CInputRef ctx (operandShape width))
    (first second : CWriteRef ctx (.unsignedWord width))
    (active : CWriteRef ctx .bit) (result : CWriteRef ctx (.unsignedWord width)) :
    (scheduledBody (model := model) input first second active result).size = 23 := by
  have guarded := guardedRemainder_size (model := model) first second (cellRead result) active
  change 1 + 7 + (1 + (1 + (guardedRemainder (model := model)
    first second (cellRead result) active).size) + 1) = 23
  rw [guarded]

private lemma lexicalBody_size (input : CInputRef ctx (operandShape width))
    (result : CWriteRef ctx (.unsignedWord width)) :
    (lexicalBody (model := model) input result).size = 26 := by
  have scheduled := scheduledBody_size (model := model) (underLoop input width)
    (currentCell ctx width) (previousCell ctx width) (conditionCell ctx width)
    (writeUnderLoop result width)
  change 1 + (1 + (1 + (scheduledBody (model := model) (underLoop input width)
    (currentCell ctx width) (previousCell ctx width) (conditionCell ctx width)
    (writeUnderLoop result width)).size)) = 26
  omega

/-- The scheduled loop stores one body, and the retained output includes all lexical scopes. -/
lemma retainedCircuit_size (input : CInputRef ctx (operandShape width))
    (key : StorageKey) (fresh : key ∉ ctx.keys) :
    (retainedCircuit (model := model) input key fresh).size = 28 := by
  let placed := input.underRetained key (.unsignedWord width) fresh
  let result := CWriteRef.retainedHead ctx key (.unsignedWord width) fresh
  have lexical := lexicalBody_size (model := model) placed result
  change 1 + 1 + (lexicalBody (model := model) placed result).size = 28
  omega

end

end QuantumAlg.ClassicalRoutines.NumberTheory.GCD
