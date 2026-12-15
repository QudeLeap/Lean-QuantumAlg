/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm
public import QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Algorithm.Borrowed
import all QuantumAlg.Core.Execution.Circuit.Restoration
import all QuantumAlg.Core.Algorithm.RelationalLaws
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Core.Algorithm.ClassicalOp
import all QuantumAlg.Core.Execution.Store
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Probability
import all QuantumAlg.Core.Execution.Borrowed.Preservation
import all QuantumAlg.Core.Algorithm.ExecutionState
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Space
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Util.Classical.Arithmetic

/-! # Actual retained result and one native addition with carry -/

namespace QuantumAlg.ClassicalEndpoints.Arithmetic.AddCarry

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Two unsigned words of the same declared width. -/
public abbrev inputShape (width : Nat) : CShape :=
  .product (.unsignedWord width) (.unsignedWord width)

/-- The low word and the carry out; there is no carry-in operand. -/
public abbrev outputShape (width : Nat) : CShape :=
  .product (.unsignedWord width) .bit

/-- The actual borrowed input is stored under key zero. -/
@[reducible] public def inputContext (width : Nat) : RuntimeCtx .classical :=
  RuntimeCtx.empty.addBorrowedInput ⟨0⟩ (inputShape width) (by decide)

private lemma resultFresh (width : Nat) :
    (⟨1⟩ : StorageKey) ∉ (inputContext width).keys := by
  change (⟨1⟩ : StorageKey) ∉ [⟨0⟩]
  decide

/-- The complete final context retains the input and the allocated result. -/
@[reducible] public def outputContext (width : Nat) : RuntimeCtx .classical :=
  (inputContext width).addRetained ⟨1⟩ (outputShape width) (resultFresh width)

/-- Read both actual input words without materializing another cell. -/
public def inputRef (width : Nat) : CInputRef (inputContext width) (inputShape width) :=
  .storage (CStorageRef.borrowedInputHead RuntimeCtx.empty ⟨0⟩ (inputShape width) (by decide))

private def resultWrite (width : Nat) :
    CWriteRef (outputContext width) (outputShape width) :=
  CWriteRef.retainedHead (inputContext width) ⟨1⟩ (outputShape width) (resultFresh width)

private def resultRead (width : Nat) :
    CInputRef (outputContext width) (outputShape width) :=
  .storage (resultWrite width).toCStorageRef

private def additionOp (width : Nat) :
    ClassicalOp (inputShape width) (outputShape width)
      (outputContext width) (outputContext width) :=
  .addCarry width (outputContext width)
    ((inputRef width).underRetained ⟨1⟩ (outputShape width) (resultFresh width))
    (resultWrite width)

private def code (width : Nat) :
    Circuit (.classical BitWord.model .empty) (inputContext width) (outputContext width) :=
  .seq (.retain (model := .classical BitWord.model .empty)
    (inputContext width) ⟨1⟩ (outputShape width) (resultFresh width))
    (BitWord.instruction (execution := .classical BitWord.model .empty) (additionOp width))

/-- Exact low-word reconstruction and carry-out for the actual initial operands. -/
@[expose] public def accepts (width : Nat) (store : Execution.Store (inputContext width))
    (output : (outputShape width).Value) : Prop :=
  let input := store.read (inputRef width)
  output.first.toNat + output.second.toBool.toNat * 2 ^ width =
      input.first.toNat + input.second.toNat ∧
    output.second.toBool =
      decide (2 ^ width ≤ input.first.toNat + input.second.toNat)

/-- Allocate the actual retained result, add the actual operands, and list every live key. -/
public def algorithm (width : Nat) :
    Algorithm (.classical BitWord.model .empty)
      (inputContext width) (outputContext width) (outputShape width) where
  run :=
    { code := code width
      output := Output.all (outputContext width) (.read (resultRead width)) }

end

end QuantumAlg.ClassicalEndpoints.Arithmetic.AddCarry
