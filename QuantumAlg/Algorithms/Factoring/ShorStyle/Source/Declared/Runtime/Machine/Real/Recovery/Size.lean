/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Verification
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.HalfOrder.GCD.Adjacent
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Size
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Size
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Size
import all QuantumAlg.Components.Classical.ConstantWord.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Static size of the actual paid capacity recovery -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery

open ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

private lemma verifyAndPack_size (refs : Refs ctx width) :
    (verifyAndPack (model := model) refs).size = 15 := by
  rw [verifyAndPack, Circuit.circuit_seq_size, PaidVerification.code_size]
  rfl

private lemma predecessorGCD_size (refs : Refs ctx width) :
    (adjacentGCD (model := model) refs false).size = 36 := by
  have trim : (FactorRecovery.NativeAdjacentWord.trim (model := model) refs.adjacent).size = 3 :=
    by
      rw [FactorRecovery.NativeAdjacentWord.trim, Circuit.circuit_ifBit_size]
      rfl
  have predecessor : (FactorRecovery.NativeAdjacentWord.code (model := model) false
      (read refs.halfPower) refs.adjacent).size = 7 := by
    change 1 + 1 + (1 + 1 +
      (FactorRecovery.NativeAdjacentWord.trim (model := model) refs.adjacent).size) = _
    rw [trim]
  rw [adjacentGCD, Circuit.circuit_seq_size, Circuit.circuit_seq_size, predecessor,
    NumberTheory.GCD.lexicalBody_size]
  rfl

private lemma successorGCD_size (refs : Refs ctx width) :
    (adjacentGCD (model := model) refs true).size = 32 := by
  rw [adjacentGCD, Circuit.circuit_seq_size, Circuit.circuit_seq_size,
    NumberTheory.GCD.lexicalBody_size]
  rfl

private lemma selectedFactor_size (refs : Refs ctx width) :
    (selectFactor (model := model) refs).size = 101 := by
  simp only [selectFactor, Circuit.circuit_seq_size, predecessorGCD_size, successorGCD_size,
    Circuit.circuit_ifBit_size, PaidVerification.code_size, verifyAndPack_size]
  rfl

private lemma recoveredOrder_size (refs : Refs ctx width) :
    (recoveredOrder (model := model) refs).size =
      OrderRecovery.Native.Runtime.codeSize (2 * width) +
        Modular.NativePower.Runtime.codeSize (2 * width + 1) + 120 := by
  have recoveryPrefix : (orderPrefix (model := model) refs).size =
      1 + OrderRecovery.Native.Runtime.codeSize (2 * width) := by
    rw [← OrderRecovery.Native.Runtime.into_size_add_three (model := model) refs.modulus
      (read refs.base) refs.phase refs.order]
    simp only [orderPrefix, Circuit.circuit_seq_size, BitWord.instruction,
      Circuit.circuit_classical_size]
    omega
  have powering : (powerPrefix (model := model) refs).size =
      2 + Modular.NativePower.Runtime.codeSize (2 * width + 1) := by
    simp only [powerPrefix, Circuit.circuit_seq_size, Modular.NativePower.Runtime.into_size,
      BitWord.instruction, Circuit.circuit_classical_size, orderWidth]
  have check : (checkOrder (model := model) refs).size = 9 := rfl
  have rejectSize : (reject (model := model) refs).size = 3 := rfl
  simp only [recoveredOrder, Circuit.circuit_seq_size, recoveryPrefix, guardOrder, check,
    Circuit.circuit_ifBit_size, halfOrder, powering, selectedFactor_size, rejectSize]
  omega

/-- Both dispatch levels charge every retained recovery and verification arm. -/
def codeSize (width : Nat) : Nat :=
  OrderRecovery.Native.Runtime.codeSize (2 * width) +
    Modular.NativePower.Runtime.codeSize (2 * width + 1) + 8 * (width + 1) + 163

/-- The borrowed divisor saves three stored nodes across the complete recovery syntax. -/
lemma code_size (refs : Refs ctx width) :
    (code (model := model) refs).size = codeSize width - 3 := by
  have first : (early (model := model) refs).size = 17 := by
    rw [early, Circuit.circuit_seq_size, verifyAndPack_size]
    rfl
  have last : (even (model := model) refs).size = 4 * (width + 1) + 17 := by
    rw [even, Circuit.circuit_seq_size, verifyAndPack_size, ConstantWord.constantWord_size]
    omega
  have clearSize : (clear (model := model) refs.zero).size = 1 := rfl
  simp only [code, Circuit.circuit_seq_size, clearSize, ConstantWord.constantWord_size,
    dispatch, Circuit.circuit_ifBit_size, oddBranch, first, recoveredOrder_size, last]
  unfold codeSize
  omega

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery
