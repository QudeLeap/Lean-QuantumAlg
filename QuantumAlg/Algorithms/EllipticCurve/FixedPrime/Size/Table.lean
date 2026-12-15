/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Coefficient.Size
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Add.Bounds
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Sub.Bounds
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Range

/-! # Complete stored syntax of the real five-column table builder -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

open Execution Modular.NativePower ClassicalAlgorithms.Modular

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width length : Nat}

namespace BatchFrame

variable (batch : BatchFrame ctx width length)

private lemma forward_pass_static_le (count : Nat) (fits : count < length) :
    (batch.forwardPass (model := model) count fits).size ≤ 1 + 10 * count := by
  have exactBound := Circuit.forRange_size_le count 9
    (fun i => batch.forwardStep (model := model) ⟨i.val + 1, by omega⟩) (by
      intro index
      simp only [forwardStep, Circuit.circuit_seq_size, Runtime.scopedMultiply_size,
        BitWord.instruction, Circuit.circuit_classical_size]
      decide)
  simpa only [forwardPass, Nat.mul_comm] using exactBound

private lemma reverse_pass_static_le (count : Nat) (fits : count < length) :
    (batch.reversePass (model := model) count fits).size ≤ 1 + 18 * count := by
  have exactBound := Circuit.forRange_size_le count 17
    (fun i => batch.reverseStep (model := model) ⟨count - i.val, by omega⟩) (by
      intro index
      simp only [reverseStep, Circuit.circuit_seq_size, Runtime.scopedMultiply_size,
        BitWord.instruction, Circuit.circuit_classical_size]
      decide)
  simpa only [reversePass, Nat.mul_comm] using exactBound

private lemma runtime_batch_static_size_le (count : Nat) (fits : count < length) :
    (batch.runtimeCircuit (model := model) count fits).size ≤ 113 + 28 * count := by
  unfold runtimeCircuit
  split
  · change 1 ≤ _
    omega
  · have forward := forward_pass_static_le (model := model) batch count fits
    have reverse := reverse_pass_static_le (model := model) batch count fits
    simp only [Circuit.circuit_seq_size, Field.Native.Shared.sharedCoefficientIntoWord_size]
    change 1 + 1 + (1 + (batch.forwardPass (model := model) count fits).size +
      (1 + 107 + (batch.reversePass count fits).size)) ≤ _
    omega

end BatchFrame

namespace TableFrame

private lemma runtime_slot_static_le (instruction : RowInstruction ctx width length)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) :
    (instruction.runtimeCircuit (model := model) modulus).size ≤ 107 := by
  cases instruction <;> simp only
    [RowInstruction.runtimeCircuit, Field.Native.Shared.sharedAddIntoWord_size,
    Field.Native.Shared.sharedSubIntoWord_size, Field.Native.Shared.sharedCoefficientIntoWord_size,
    Runtime.scopedMultiply_size, BitWord.instruction, Circuit.circuit_classical_size] <;> decide

variable (table : TableFrame ctx width length)

private lemma double_row_static_le (source destination : Fin length) :
    (table.runtimeDoubleRow (model := model) source destination).size ≤ 1621 :=
  Circuit.forRange_size_le 15 107
    (fun index => (table.doubleInstructions source destination index).runtimeCircuit table.modulus)
    (fun index => runtime_slot_static_le (model := model)
      (table.doubleInstructions source destination index) table.modulus)

private lemma denominator_static_size (seed row : Fin length) :
    (table.denominatorRow (model := model) seed row).size = 20 := by
  simp only [denominatorRow, Circuit.circuit_seq_size, Field.Native.Shared.sharedSubIntoWord_size,
    BitWord.instruction, Circuit.circuit_classical_size]

private lemma extend_static_size_le (seed row destination : Fin length) :
    (table.extendRow (model := model) seed row destination).size ≤ 191 := by
  unfold extendRow
  apply Circuit.forRange_size_le 10 18
  intro index
  fin_cases index <;> simp [Field.Native.Shared.sharedSubIntoWord_size, Runtime.scopedMultiply_size,
    BitWord.instruction, Circuit.circuit_classical_size]

private lemma tangent_static_size_le (row : Fin length) :
    (table.tangentDenominatorRow (model := model) row).size ≤ 58 := by
  unfold tangentDenominatorRow
  apply Circuit.forRange_size_le 3 18
  intro index
  fin_cases index <;> simp [Field.Native.Shared.sharedAddIntoWord_size,
    Field.Native.Shared.sharedSubIntoWord_size, BitWord.instruction, Circuit.circuit_classical_size]

private lemma finish_static_size_le (row : Fin length) :
    (table.finishRow (model := model) row).size ≤ 286 := by
  unfold finishRow
  apply Circuit.forRange_size_le 15 18
  intro index
  fin_cases index <;> simp [Field.Native.Shared.sharedAddIntoWord_size,
    Field.Native.Shared.sharedSubIntoWord_size, Runtime.scopedMultiply_size, BitWord.instruction,
    Circuit.circuit_classical_size]

private lemma clear_static_size_le (row : Fin length) :
    (table.clearIdentityRow (model := model) row).size ≤ 11 := by
  unfold clearIdentityRow
  apply Circuit.forRange_size_le 5 1
  intro index
  fin_cases index <;> rfl

variable {digit : Nat} (window : TableFrame ctx width (2 ^ digit))

private lemma seed_static_size_le (level : Fin digit) :
    (window.runtimePrepareSeed (model := model) level).size ≤ 1621 := by
  unfold runtimePrepareSeed
  split
  · simp only
    [seedRow, BitWord.instruction, Circuit.circuit_seq_size, Circuit.circuit_classical_size]
    decide
  · exact double_row_static_le (model := model) window _ _

private lemma layer_static_size_le (level : Fin digit) :
    (window.runtimeLayerCircuit (model := model) level).size ≤ 1739 + 241 * (2 ^ digit - 1) := by
  let count := layerCount level
  have oldRows : count ≤ 2 ^ digit - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right Nat.zero_lt_two level.isLt.le) _
  have fits : count < 2 ^ digit := by
    have power := Nat.two_pow_pos digit
    omega
  have seed := seed_static_size_le (model := model) window level
  have denominators := Circuit.forRange_size_le count 20
    (fun index => window.denominatorRow (model :=
      model) (layerSeed digit level) (oldRow level index))
    (fun index => (denominator_static_size (model := model) window _ _).le)
  have extension := Circuit.forRange_size_le count 191
    (fun index => window.extendRow (model := model)
      (layerSeed digit level) (oldRow level index) (newRow level index))
    (fun index => extend_static_size_le (model := model) window _ _ _)
  have inverses := BatchFrame.runtime_batch_static_size_le (model := model) window.batch count fits
  unfold runtimeLayerCircuit
  simp only [Circuit.circuit_seq_size]
  dsimp only [count] at denominators extension inverses
  omega

private def complete_table_static_budget (digit : Nat) : Nat :=
  let nonzero := 2 ^ digit - 1
  131 + digit * (1740 + 241 * nonzero) + 374 * nonzero

private lemma runtime_table_static_size_le :
    (window.runtimeCircuit (model := model)).size ≤ complete_table_static_budget digit := by
  let count := 2 ^ digit - 1
  have fits : count < 2 ^ digit := by have := Nat.two_pow_pos digit; omega
  have layers := Circuit.forRange_size_le digit (1739 + 241 * count)
    (window.runtimeLayerCircuit (model := model)) (layer_static_size_le (model := model) window)
  have tangent := Circuit.forRange_size_le count 58
    (fun index => window.tangentDenominatorRow (model := model) (nonzeroRow digit index))
    (fun _ => tangent_static_size_le (model := model) window _)
  have inverse := BatchFrame.runtime_batch_static_size_le (model := model) window.batch count fits
  have finish := Circuit.forRange_size_le count 286
    (fun index => window.finishRow (model := model) (nonzeroRow digit index))
    (fun _ => finish_static_size_le (model := model) window _)
  have clear := clear_static_size_le (model := model) window ⟨0, Nat.two_pow_pos digit⟩
  unfold runtimeCircuit complete_table_static_budget
  simp only [Circuit.circuit_seq_size]
  dsimp only [count] at layers tangent inverse finish
  have layerBudget : 1739 + 241 * (2 ^ digit - 1) + 1 = 1740 + 241 * (2 ^ digit - 1) := by
    omega
  rw [layerBudget] at layers
  omega

end TableFrame

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables
