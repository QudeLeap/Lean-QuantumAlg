/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm
public import QuantumAlg.Components.Classical.Model.BitWord.Execution
public import QuantumAlg.Components.Classical.NumberTheory.GCD.Resources
import all QuantumAlg.Core.Algorithm.Borrowed
import all QuantumAlg.Core.Execution.Circuit.Restoration
import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Core.Algorithm.RelationalLaws
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Components.Classical.Word
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Preservation
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Resources
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Space

/-! # Actual native Euclidean schedule and retained result -/

namespace QuantumAlg.ClassicalEndpoints.NumberTheory.GCD

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

open ClassicalRoutines.NumberTheory.GCD

/-- Two intrinsically bounded unsigned words, including the unique zero-width pair. -/
public abbrev inputShape (width : Nat) : CShape :=
  .product (.unsignedWord width) (.unsignedWord width)

/-- One intrinsically bounded unsigned greatest-common-divisor result. -/
public abbrev outputShape (width : Nat) : CShape := .unsignedWord width

/-- The actual input pair is borrowed classical storage under key zero. -/
@[reducible] public def inputContext (width : Nat) : RuntimeCtx .classical :=
  RuntimeCtx.empty.addBorrowedInput ⟨0⟩ (inputShape width) (by decide)

private lemma resultFresh (width : Nat) :
    (⟨1⟩ : StorageKey) ∉ (inputContext width).keys := by
  change (⟨1⟩ : StorageKey) ∉ [⟨0⟩]
  decide

/-- The final context keeps the complete borrowed pair and the actual retained result. -/
@[reducible] public def outputContext (width : Nat) : RuntimeCtx .classical :=
  (inputContext width).addRetained ⟨1⟩ (outputShape width) (resultFresh width)

/-- Read the existing input pair structurally. -/
public def inputRef (width : Nat) : CInputRef (inputContext width) (inputShape width) :=
  .storage (CStorageRef.borrowedInputHead RuntimeCtx.empty ⟨0⟩ (inputShape width) (by decide))

private def resultRead (width : Nat) : CInputRef (outputContext width) (outputShape width) :=
  retainedRead (inputContext width) width ⟨1⟩ (resultFresh width)

private def code (width : Nat) : Circuit (.classical BitWord.model .empty) (inputContext width)
  (outputContext width) :=
  retainedCircuit (model := .classical BitWord.model .empty) (inputRef width) ⟨1⟩ (resultFresh
    width)

/-- The actual unsigned output contains the greatest common divisor of the original operands. -/
@[expose] public def accepts (width : Nat) (store : Execution.Store (inputContext width))
    (output : (outputShape width).Value) : Prop :=
  output.toNat = Nat.gcd (store.read (inputRef width)).first.toNat
    (store.read (inputRef width)).second.toNat

/-- Execute the expanded circuit and explicitly list every final live key. -/
public def algorithm (width : Nat) :
    Algorithm (.classical BitWord.model .empty) (inputContext width) (outputContext width)
      (outputShape width) where
  run :=
    { code := code width
      output := Output.all (outputContext width) (.read (resultRead width)) }

/-- Both actual final live keys appear in the complete output manifest. -/
public lemma gcdNative_output_listing (width : Nat) :
    (algorithm width).run.output.listing = (outputContext width).keys := (rfl)

end

end QuantumAlg.ClassicalEndpoints.NumberTheory.GCD
