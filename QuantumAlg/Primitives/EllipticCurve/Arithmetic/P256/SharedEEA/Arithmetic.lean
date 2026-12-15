/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Remainder.Parallel.Counts
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Arithmetic.Counts
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Address.Resources
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Remainder.Window.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Components
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Arithmetic.Toggle.Resources
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Coefficient.Prepared.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Coefficient.Prepared.Inverse.Resources

/-! # P-256 certificates for the paired remainder and the two selected instructions -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.RemainderAddress.Parallel

noncomputable section

open EncodedBit

private lemma p256_prepare_counts_direct :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (prepareProgram 256 (by decide)).eventCost ≤ 4716 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (prepareProgram 256 (by decide)).eventCost ≤ 9456 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
        (prepareProgram 256 (by decide)).eventCost = 2 := by
  have address := ArithmeticAddress.p256_remainderProgram_counts
  have alignment := ArithmeticAlignment.Parallel.p256_pairProgram_counts_direct .shift
  have addressSingle := ArithmeticAddress.p256_remainderProgram_singleQubit_count
  simp only [prepareProgram, UnitaryCircuit.seq_eventCost, ResourcePool.count_add]
  exact ⟨by omega, by omega, by omega⟩

/-- Toffoli cap retains both full actual preparations and the original arithmetic mode. -/
lemma p256_program_toffoli_direct (signed : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (program 256 (by decide) signed).eventCost ≤
        9432 + (if signed then 7839 else 6545) := by
  have preparation := p256_prepare_counts_direct.1
  rw [program, PredicateCompute.program_eventCost, ResourcePool.count_add,
    ResourcePool.count_nsmul, RemainderWindow.p256_program_toffoli_count]
  omega

/-- Every actual CNOT is retained independently of the unchanged Toffoli cap. -/
lemma p256_program_cnot_direct (signed : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (program 256 (by decide) signed).eventCost ≤ 22068 := by
  have preparation := p256_prepare_counts_direct.2.1
  rw [program, PredicateCompute.program_eventCost, ResourcePool.count_add,
    ResourcePool.count_nsmul, RemainderWindow.p256_program_cnot_count]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 preparation) 3156

/-- Exact native one-qubit multiplicity includes both loader masks and the entire window. -/
lemma p256_program_singleQubit_direct (signed : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (program 256 (by decide) signed).eventCost = 3196 := by
  rw [program, PredicateCompute.program_eventCost, ResourcePool.count_add,
    ResourcePool.count_nsmul, p256_prepare_counts_direct.2.2,
    RemainderWindow.p256_program_singleQubit_count]

private lemma p256_prepare_time_direct :
    (prepareProgram 256 (by decide)).evaluatedEventDepth Resource.Event.quantumDuration ≤
      9461 := by
  have address := ArithmeticAddress.p256_remainderProgram_quantumTime_le
  have alignment := ArithmeticAlignment.Parallel.p256_pairProgram_quantumTime_direct .shift
  rw [prepareProgram, UnitaryCircuit.evaluatedEventDepth_seq]
  omega

/-- Actual duration follows the same scheduled preparations and complete window execution. -/
lemma p256_program_quantumTime_direct (signed : Bool) :
    (program 256 (by decide) signed).evaluatedEventDepth Resource.Event.quantumDuration ≤
      18922 + (if signed then 14187 else 12893) := by
  have preparation := p256_prepare_time_direct
  rw [program, PredicateCompute.program_quantumTime, RemainderWindow.p256_program_quantumTime]
  omega

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.RemainderAddress.Parallel

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel

noncomputable section

open EncodedBit

/-- Fixed caps retain all guard and arithmetic occurrences, including both native adjoints. -/
def p256_instructionTimeBound (signed coefficient : Bool) : Nat :=
  if signed then if coefficient then 22843 else 41209
  else if coefficient then 22037 else 43435

private lemma body_toffoli_direct (signed coefficient : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (arithmeticBody 256 (by decide) signed coefficient).eventCost ≤
        (if coefficient then 696 else 9432) + (if signed then 7839 else 6545) := by
  cases coefficient <;> cases signed
  · exact RemainderAddress.Parallel.p256_program_toffoli_direct false
  · change ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (RemainderAddress.Parallel.inverseProgram 256 (by decide) true).eventCost ≤ _
    rw [RemainderAddress.Parallel.inverseProgram_nativePool]
    exact RemainderAddress.Parallel.p256_program_toffoli_direct true
  · change ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (CoefficientAddress.inverseProgram 256 (by decide) false).eventCost ≤ 696 + 6545
    rw [CoefficientAddress.inverseProgram_eventCost, CoefficientAddress.p256_program_toffoli_count]
    exact le_rfl
  · exact (CoefficientAddress.p256_program_toffoli_count true).le

private lemma body_cnot_direct (signed coefficient : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (arithmeticBody 256 (by decide) signed coefficient).eventCost ≤
        if coefficient then 3160 else 22068 := by
  cases coefficient <;> cases signed
  · exact RemainderAddress.Parallel.p256_program_cnot_direct false
  · change ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (RemainderAddress.Parallel.inverseProgram 256 (by decide) true).eventCost ≤ _
    rw [RemainderAddress.Parallel.inverseProgram_nativePool]
    exact RemainderAddress.Parallel.p256_program_cnot_direct true
  · change ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (CoefficientAddress.inverseProgram 256 (by decide) false).eventCost ≤ 3160
    rw [CoefficientAddress.inverseProgram_eventCost, CoefficientAddress.p256_program_cnot_count]
  · exact (CoefficientAddress.p256_program_cnot_count true).le

private lemma body_singleQubit_direct (signed coefficient : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (arithmeticBody 256 (by decide) signed coefficient).eventCost =
        3196 := by
  cases coefficient <;> cases signed
  · exact RemainderAddress.Parallel.p256_program_singleQubit_direct false
  · change ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (RemainderAddress.Parallel.inverseProgram 256 (by decide) true).eventCost = _
    rw [RemainderAddress.Parallel.inverseProgram_nativePool]
    exact RemainderAddress.Parallel.p256_program_singleQubit_direct true
  · change ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (CoefficientAddress.inverseProgram 256 (by decide) false).eventCost = 3196
    rw [CoefficientAddress.inverseProgram_eventCost,
      CoefficientAddress.p256_program_singleQubit_count]
  · exact CoefficientAddress.p256_program_singleQubit_count true

private lemma body_quantumTime_direct (signed coefficient : Bool) :
    (arithmeticBody 256 (by decide) signed coefficient).evaluatedEventDepth
      Resource.Event.quantumDuration ≤
        (if coefficient then 704 else 18922) + (if signed then 14187 else 12893) := by
  cases coefficient <;> cases signed
  · exact RemainderAddress.Parallel.p256_program_quantumTime_direct false
  · change ((RemainderAddress.Parallel.program 256 (by decide) true).dagger
      (AlgorithmGate.oracleFreeAdjoints .empty)).evaluatedEventDepth
        Resource.Event.quantumDuration ≤ 18922 + 14187
    rw [AlgorithmGate.algorithmGate_emptyAdjoints_quantumTime]
    exact RemainderAddress.Parallel.p256_program_quantumTime_direct true
  · change (CoefficientAddress.inverseProgram 256 (by decide) false).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ 704 + 12893
    rw [CoefficientAddress.inverseProgram_quantumTime,
      CoefficientAddress.p256_program_quantumTime]
    simp
  · exact (CoefficientAddress.p256_program_quantumTime true).le

/-- Independent original four-case native Toffoli caps. -/
def p256_instructionToffoliBound (signed coefficient : Bool) : Nat :=
  if signed then if coefficient then 12227 else 20679
  else if coefficient then 11397 else 22665

/-- Independent original four-case native CNOT caps. -/
def p256_instructionCnotBound (signed coefficient : Bool) : Nat :=
  if signed then if coefficient then 5276 else 24844
  else if coefficient then 5300 else 25084

lemma p256_instructionProgram_toffoli_direct (signed coefficient : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (instructionProgram 256 (by decide) signed coefficient).eventCost ≤
        p256_instructionToffoliBound signed coefficient := by
  have body := body_toffoli_direct signed coefficient
  rw [instructionProgram_nativePool, ResourcePool.count_add, ResourcePool.count_nsmul,
    ControlledArithmeticToggle.p256_program_toffoli_count]
  cases signed <;> cases coefficient <;>
    simp only [p256_instructionToffoliBound, ArithmeticGuard.p256_phaseToffoli,
      Bool.false_eq_true, ite_false, ite_true] at * <;> omega

lemma p256_instructionProgram_cnot_direct (signed coefficient : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (instructionProgram 256 (by decide) signed coefficient).eventCost ≤
        p256_instructionCnotBound signed coefficient := by
  have body := body_cnot_direct signed coefficient
  rw [instructionProgram_nativePool, ResourcePool.count_add, ResourcePool.count_nsmul,
    ControlledArithmeticToggle.p256_program_cnot_count]
  cases signed <;> cases coefficient <;>
    simp only [p256_instructionCnotBound, ArithmeticGuard.p256_phaseSingleQubit,
      Bool.false_eq_true, ite_false, ite_true] at * <;> omega

lemma p256_instructionProgram_singleQubit_direct (signed coefficient : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (instructionProgram 256 (by decide) signed coefficient).eventCost = 5340 := by
  rw [instructionProgram_nativePool, ResourcePool.count_add, ResourcePool.count_nsmul,
    ControlledArithmeticToggle.p256_program_singleQubit_count, body_singleQubit_direct]

lemma p256_instructionProgram_quantumTime_direct (signed coefficient : Bool) :
    (instructionProgram 256 (by decide) signed coefficient).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ p256_instructionTimeBound signed coefficient := by
  have toggle := ControlledArithmeticToggle.p256_program_quantumTime_le signed coefficient
  have body := body_quantumTime_direct signed coefficient
  rw [instructionProgram_quantumTime]
  cases signed <;> cases coefficient <;>
    simp only [p256_instructionTimeBound, ArithmeticGuard.p256_phaseSingleQubit,
      ArithmeticGuard.p256_phaseToffoli, Bool.false_eq_true, ite_false, ite_true] at * <;> omega

lemma p256_arithmeticProgram_toffoli_direct (coefficient : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (arithmeticProgram 256 (by decide) coefficient).eventCost ≤
        if coefficient then 23625 else 43348 := by
  have first := p256_instructionProgram_toffoli_direct (!coefficient) coefficient
  have last := p256_instructionProgram_toffoli_direct coefficient coefficient
  rw [arithmeticProgram_nativePool, ResourcePool.count_add, ResourcePool.count_add,
    ControlledArithmeticBlocks.sign_program_toffoli_count]
  cases coefficient <;>
    simp only [p256_instructionToffoliBound, Bool.false_eq_true, ite_false, ite_true,
      Bool.not_false, Bool.not_true] at * <;> omega

lemma p256_arithmeticProgram_cnot_direct (coefficient : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (arithmeticProgram 256 (by decide) coefficient).eventCost ≤
        if coefficient then 10576 else 49930 := by
  have first := p256_instructionProgram_cnot_direct (!coefficient) coefficient
  have last := p256_instructionProgram_cnot_direct coefficient coefficient
  rw [arithmeticProgram_nativePool, ResourcePool.count_add, ResourcePool.count_add,
    ControlledArithmeticBlocks.sign_program_cnot_count]
  cases coefficient <;>
    simp only [p256_instructionCnotBound, Bool.false_eq_true, ite_false, ite_true,
      Bool.not_false, Bool.not_true] at * <;> omega

lemma p256_arithmeticProgram_singleQubit_direct (coefficient : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (arithmeticProgram 256 (by decide) coefficient).eventCost = 10680 := by
  rw [arithmeticProgram_nativePool, ResourcePool.count_add, ResourcePool.count_add,
    p256_instructionProgram_singleQubit_direct, p256_instructionProgram_singleQubit_direct,
    ControlledSourceWord.program_singleQubit_count]

lemma p256_arithmeticProgram_quantumTime_direct (coefficient : Bool) :
    (arithmeticProgram 256 (by decide) coefficient).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ if coefficient then 44881 else 84650 := by
  have first := p256_instructionProgram_quantumTime_direct (!coefficient) coefficient
  have last := p256_instructionProgram_quantumTime_direct coefficient coefficient
  rw [arithmeticProgram, UnitaryCircuit.evaluatedEventDepth_seq,
    UnitaryCircuit.evaluatedEventDepth_seq, ControlledArithmeticBlocks.sign_program_quantumTime]
  cases coefficient <;>
    simp only [p256_instructionTimeBound, Bool.false_eq_true, ite_false, ite_true,
      Bool.not_false, Bool.not_true] at * <;> omega

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel
