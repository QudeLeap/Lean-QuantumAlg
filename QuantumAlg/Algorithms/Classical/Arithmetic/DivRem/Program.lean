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
import all QuantumAlg.Core.Execution.Input
import all QuantumAlg.Core.Execution.Borrowed.Support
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

/-! # Actual retained result and one native DivRem operation -/

namespace QuantumAlg.ClassicalEndpoints.Arithmetic.DivRem

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The numerator and divisor have independently declared unsigned widths. -/
public abbrev inputShape (numeratorWidth divisorWidth : Nat) : CShape :=
  .product (.unsignedWord numeratorWidth) (.unsignedWord divisorWidth)

/-- The quotient uses the numerator width and the remainder the divisor width. -/
public abbrev outputShape (numeratorWidth divisorWidth : Nat) : CShape :=
  .product (.unsignedWord numeratorWidth) (.unsignedWord divisorWidth)

/-- The actual borrowed input is stored under key zero. -/
@[reducible] public def inputContext (numeratorWidth divisorWidth : Nat) : RuntimeCtx .classical :=
  RuntimeCtx.empty.addBorrowedInput ⟨0⟩ (inputShape numeratorWidth divisorWidth) (by decide)

private lemma resultFresh (numeratorWidth divisorWidth : Nat) :
    (⟨1⟩ : StorageKey) ∉ (inputContext numeratorWidth divisorWidth).keys := by
  change (⟨1⟩ : StorageKey) ∉ [⟨0⟩]
  decide

/-- The complete final context retains the input and the allocated result. -/
@[reducible] public def outputContext (numeratorWidth divisorWidth : Nat) : RuntimeCtx .classical :=
  (inputContext numeratorWidth divisorWidth).addRetained ⟨1⟩ (outputShape numeratorWidth
    divisorWidth) (resultFresh numeratorWidth divisorWidth)

/-- Read both actual input words without materializing another cell. -/
public def inputRef (numeratorWidth divisorWidth : Nat) : CInputRef (inputContext numeratorWidth
  divisorWidth) (inputShape numeratorWidth divisorWidth) :=
  .storage (CStorageRef.borrowedInputHead RuntimeCtx.empty ⟨0⟩ (inputShape numeratorWidth
    divisorWidth) (by decide))

private def resultWrite (numeratorWidth divisorWidth : Nat) :
    CWriteRef (outputContext numeratorWidth divisorWidth) (outputShape numeratorWidth
      divisorWidth) :=
  CWriteRef.retainedHead (inputContext numeratorWidth divisorWidth) ⟨1⟩ (outputShape
    numeratorWidth divisorWidth) (resultFresh numeratorWidth divisorWidth)

private def resultRead (numeratorWidth divisorWidth : Nat) :
    CInputRef (outputContext numeratorWidth divisorWidth) (outputShape numeratorWidth
      divisorWidth) :=
  .storage (resultWrite numeratorWidth divisorWidth).toCStorageRef

private def divRemOp (numeratorWidth divisorWidth : Nat) :
    ClassicalOp (inputShape numeratorWidth divisorWidth) (outputShape numeratorWidth divisorWidth)
      (outputContext numeratorWidth divisorWidth) (outputContext numeratorWidth divisorWidth) :=
  .divRem numeratorWidth divisorWidth (outputContext numeratorWidth divisorWidth)
    ((inputRef numeratorWidth divisorWidth).underRetained ⟨1⟩ (outputShape numeratorWidth
      divisorWidth) (resultFresh numeratorWidth divisorWidth))
    (resultWrite numeratorWidth divisorWidth)

private def code (numeratorWidth divisorWidth : Nat) :
    Circuit (.classical BitWord.model .empty)
      (inputContext numeratorWidth divisorWidth) (outputContext numeratorWidth divisorWidth) :=
  .seq (.retain (model := .classical BitWord.model .empty)
    (inputContext numeratorWidth divisorWidth) ⟨1⟩ (outputShape numeratorWidth divisorWidth)
      (resultFresh numeratorWidth divisorWidth))
    (BitWord.instruction (execution := .classical BitWord.model .empty)
      (divRemOp numeratorWidth divisorWidth))

/-- The actual divisor is nonzero in every supported local input block. -/
@[expose] public def valid (numeratorWidth divisorWidth : Nat)
    (state : ExecutionState (Execution.Store (inputContext numeratorWidth divisorWidth))
      (inputContext numeratorWidth divisorWidth).register) : Prop :=
  ∀ store, 0 < (state.block store).mass →
    (store.read (inputRef numeratorWidth divisorWidth)).second.toNat ≠ 0

/-- Exact Euclidean division of the actual initial operands, including the valid divisor. -/
@[expose] public def accepts (numeratorWidth divisorWidth : Nat)
    (store : Execution.Store (inputContext numeratorWidth divisorWidth))
    (output : (outputShape numeratorWidth divisorWidth).Value) : Prop :=
  let input := store.read (inputRef numeratorWidth divisorWidth)
  input.second.toNat ≠ 0 ∧
    output.first.toNat * input.second.toNat + output.second.toNat = input.first.toNat ∧
    output.second.toNat < input.second.toNat

/-- Allocate both results, divide the actual operands, and list every live key. -/
public def algorithm (numeratorWidth divisorWidth : Nat) :
    Algorithm (.classical BitWord.model .empty) (inputContext numeratorWidth divisorWidth)
      (outputContext numeratorWidth
      divisorWidth) (outputShape numeratorWidth divisorWidth) where
  run :=
    { code := code numeratorWidth divisorWidth
      output := Output.all (outputContext numeratorWidth divisorWidth) (.read (resultRead
        numeratorWidth divisorWidth)) }

end

end QuantumAlg.ClassicalEndpoints.Arithmetic.DivRem
