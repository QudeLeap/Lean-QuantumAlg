/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.ZReset.Endpoint
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.ZReset.Endpoint
import all QuantumAlg.Primitives.ZReset.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Independent allowances for the one-qudit reset endpoints -/

namespace QuantumAlg.ZReset.Owned

variable {gates : GateModel} {oracles : OracleModel} {dimension : ℕ+}

/-- One retained measurement and every stored correction arm. -/
public def retainedCodeSizeLimit (dimension : ℕ+) (correctionSize : Nat) : Nat :=
  dimension * (correctionSize + 2) + 1

/-- Allocate the result cell and run the same complete retained correction tree. -/
public def codeSizeLimit (dimension : ℕ+) (correctionSize : Nat) : Nat :=
  2 + retainedCodeSizeLimit dimension correctionSize

/-- The ordinary allocated reset and the second retained reset both contribute. -/
public def repeatedCodeSizeLimit (dimension : ℕ+) (correctionSize : Nat) : Nat :=
  1 + codeSizeLimit dimension correctionSize + retainedCodeSizeLimit dimension correctionSize

/-- A shared caller-supplied correction bound controls every stored arm. -/
public lemma retainedAlgorithm_codeSize_le
    (realizations : QuditShift.Realizations gates oracles
      (outputContext dimension).quantumLayout (wire dimension)) (correctionSize : Nat)
    (bounded : ∀ amount, (realizations amount).circuit.size ≤ correctionSize) :
    (retainedAlgorithm dimension realizations).run.code.size ≤
      retainedCodeSizeLimit dimension correctionSize := by
  exact ZReset.circuit_size_le (wire dimension) (resultWrite dimension)
    realizations correctionSize bounded

/-- The allocation and serial node in the actual algorithm contribute two further nodes. -/
public lemma algorithm_codeSize_le
    (realizations : QuditShift.Realizations gates oracles
      (outputContext dimension).quantumLayout (wire dimension)) (correctionSize : Nat)
    (bounded : ∀ amount, (realizations amount).circuit.size ≤ correctionSize) :
    (algorithm dimension realizations).run.code.size ≤ codeSizeLimit dimension correctionSize := by
  exact Nat.add_le_add_left (retainedAlgorithm_codeSize_le realizations correctionSize bounded) 2

/-- Both stored trees are counted even though the second measurement is deterministic. -/
public lemma repeatedAlgorithm_codeSize_le
    (realizations : QuditShift.Realizations gates oracles
      (outputContext dimension).quantumLayout (wire dimension)) (correctionSize : Nat)
    (bounded : ∀ amount, (realizations amount).circuit.size ≤ correctionSize) :
    (repeatedAlgorithm dimension realizations).run.code.size ≤
      repeatedCodeSizeLimit dimension correctionSize := by
  have first := algorithm_codeSize_le realizations correctionSize bounded
  have second := retainedAlgorithm_codeSize_le realizations correctionSize bounded
  exact Nat.add_le_add (Nat.add_le_add_left first 1) second

end QuantumAlg.ZReset.Owned
