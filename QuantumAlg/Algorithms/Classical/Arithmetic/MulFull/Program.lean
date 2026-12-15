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

/-! # Actual retained result and one native MulFull operation -/

namespace QuantumAlg.ClassicalEndpoints.Arithmetic.MulFull

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Two unsigned words with independently declared widths. -/
public abbrev inputShape (leftWidth rightWidth : Nat) : CShape :=
  .product (.unsignedWord leftWidth) (.unsignedWord rightWidth)

/-- The full product uses the sum of the operand widths. -/
public abbrev outputShape (leftWidth rightWidth : Nat) : CShape :=
  .unsignedWord (leftWidth + rightWidth)

/-- The actual borrowed input is stored under key zero. -/
@[reducible] public def inputContext (leftWidth rightWidth : Nat) : RuntimeCtx .classical :=
  RuntimeCtx.empty.addBorrowedInput ⟨0⟩ (inputShape leftWidth rightWidth) (by decide)

private lemma resultFresh (leftWidth rightWidth : Nat) :
    (⟨1⟩ : StorageKey) ∉ (inputContext leftWidth rightWidth).keys := by
  change (⟨1⟩ : StorageKey) ∉ [⟨0⟩]
  decide

/-- The complete final context retains the input and the allocated result. -/
@[reducible] public def outputContext (leftWidth rightWidth : Nat) : RuntimeCtx .classical :=
  (inputContext leftWidth rightWidth).addRetained ⟨1⟩ (outputShape leftWidth rightWidth)
    (resultFresh leftWidth rightWidth)

/-- Read both actual input words without materializing another cell. -/
public def inputRef (leftWidth rightWidth : Nat) : CInputRef (inputContext leftWidth rightWidth)
  (inputShape leftWidth rightWidth) :=
  .storage (CStorageRef.borrowedInputHead RuntimeCtx.empty ⟨0⟩ (inputShape leftWidth rightWidth)
    (by decide))

private def resultWrite (leftWidth rightWidth : Nat) :
    CWriteRef (outputContext leftWidth rightWidth) (outputShape leftWidth rightWidth) :=
  CWriteRef.retainedHead (inputContext leftWidth rightWidth) ⟨1⟩ (outputShape leftWidth
    rightWidth) (resultFresh leftWidth rightWidth)

private def resultRead (leftWidth rightWidth : Nat) :
    CInputRef (outputContext leftWidth rightWidth) (outputShape leftWidth rightWidth) :=
  .storage (resultWrite leftWidth rightWidth).toCStorageRef

private def mulFullOp (leftWidth rightWidth : Nat) :
    ClassicalOp (inputShape leftWidth rightWidth) (outputShape leftWidth rightWidth)
      (outputContext leftWidth rightWidth) (outputContext leftWidth rightWidth) :=
  .mulFull leftWidth rightWidth (outputContext leftWidth rightWidth)
    ((inputRef leftWidth rightWidth).underRetained ⟨1⟩ (outputShape leftWidth rightWidth)
      (resultFresh leftWidth rightWidth))
    (resultWrite leftWidth rightWidth)

private def code (leftWidth rightWidth : Nat) :
    Circuit (.classical BitWord.model .empty)
      (inputContext leftWidth rightWidth) (outputContext leftWidth rightWidth) :=
  .seq (.retain (model := .classical BitWord.model .empty)
    (inputContext leftWidth rightWidth) ⟨1⟩ (outputShape leftWidth rightWidth) (resultFresh
      leftWidth rightWidth))
    (BitWord.instruction (execution := .classical BitWord.model .empty)
      (mulFullOp leftWidth rightWidth))

/-- The full result equals the product of the actual initial operands. -/
@[expose] public def accepts (leftWidth rightWidth : Nat)
    (store : Execution.Store (inputContext leftWidth rightWidth))
    (output : (outputShape leftWidth rightWidth).Value) : Prop :=
  let input := store.read (inputRef leftWidth rightWidth)
  output.toNat = input.first.toNat * input.second.toNat

/-- Allocate the full product, multiply the actual factors, and list every live key. -/
public def algorithm (leftWidth rightWidth : Nat) :
    Algorithm (.classical BitWord.model .empty) (inputContext leftWidth rightWidth) (outputContext
      leftWidth rightWidth)
      (outputShape leftWidth rightWidth) where
  run :=
    { code := code leftWidth rightWidth
      output := Output.all (outputContext leftWidth rightWidth) (.read (resultRead leftWidth
        rightWidth)) }

end

end QuantumAlg.ClassicalEndpoints.Arithmetic.MulFull
