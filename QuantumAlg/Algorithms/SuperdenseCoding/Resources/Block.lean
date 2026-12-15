/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.SuperdenseCoding.Resources
import all QuantumAlg.Algorithms.SuperdenseCoding.Resources
import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Resources.Events
import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Resources.Ledger

/-! # One Superdense Coding block and its two paid stored-message copies -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

/-- Three possible one-qubit gates and one CNOT in each encoding and decoding block. -/
@[expose] public def blockBudget : ResourcePool model :=
  3 • ResourcePool.singleton (model := model) (.gate .singleQubit) +
    ResourcePool.singleton (model := model) (.gate .cnot)

/-- Each physical block also reads two stored bits and measures both qubits. -/
public lemma eventBudget_eq_blocks (count : Nat) :
    eventBudget count = count • blockBudget +
      (2 * count) • ResourcePool.singleton (model := model) (.measurement (2 : ℕ+)) +
      (2 * count) • ResourcePool.singleton (model := model) (.classicalOperation (.bit .copy)) := by
  simp only [eventBudget, nativeEventBudget, encoderBudget, encodingLayerBudget, decodePairBudget,
    blockBudget, pauliBucket, copyBucket, two_mul, add_nsmul, nsmul_add, succ_nsmul,
    zero_nsmul, zero_add]
  ac_rfl

end

end QuantumAlg.SuperdenseCoding.Execution
