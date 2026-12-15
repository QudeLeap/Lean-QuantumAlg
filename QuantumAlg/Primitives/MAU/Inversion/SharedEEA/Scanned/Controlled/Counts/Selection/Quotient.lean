/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Selection
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Source.Control
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.SignQuotient
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Phase.Quotient.Gates
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.LowShift.Increment

/-! # P-256 certificates for the selected sign and quotient operation -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.AddressPreparation

noncomputable section

open EncodedBit NumberTheory.SharedEEA

private lemma p256_ttk_singleQubit_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (Addition.TTK.lowRippleProgram (ScanMetadata.addressWidth 256)).eventCost = 0 := by
  simpa using Addition.TTK.ttkLowRipple_native_count (ScanMetadata.addressWidth 256)
    (.gate .singleQubit)

/-- All five actual address components retain their complete native multiplicities. -/
lemma p256_program_counts :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (program 256).eventCost = 36 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (program 256).eventCost = 100 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
        (program 256).eventCost = 4 := by
  simp only [program, UnitaryCircuit.seq_eventCost, ResourcePool.count_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [(copy_counts 256).1, addition_pool, prefix_pool,
      Addition.TTK.ttkLowRipple_toffoli_count, (phase_counts 256).1]
    decide
  · rw [(copy_counts 256).2.1, addition_pool, prefix_pool,
      Addition.TTK.ttkLowRipple_cnot_count, (phase_counts 256).2.1]
    decide
  · rw [(copy_counts 256).2.2, addition_pool, prefix_pool,
      p256_ttk_singleQubit_count, (phase_counts 256).2.2]

/-- The actual parallel copy and both native TTK schedules remain in the complete address bound. -/
lemma p256_program_quantumTime_le :
    (program 256).evaluatedEventDepth Resource.Event.quantumDuration ≤ 97 := by
  have addition := Addition.TTK.ttkParallelLowRipple_quantumTime_le
    (ScanMetadata.addressWidth 256) (by decide)
  have prefixSchedule := addition
  rw [← AddressAddition.program_evaluatedEventDepth] at addition
  rw [← (PrefixAddition.placement 256).program_evaluatedEventDepth] at prefixSchedule
  change (PrefixAddition.program 256).evaluatedEventDepth Resource.Event.quantumDuration ≤ _
    at prefixSchedule
  simp only [program, UnitaryCircuit.evaluatedEventDepth_seq,
    copy_quantumTime, phase_quantumTime]
  have numeric : 5 * ScanMetadata.addressWidth 256 - 5 = 45 := by decide
  rw [numeric] at addition prefixSchedule
  omega

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.AddressPreparation

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.SelectionScan

noncomputable section

open EncodedBit WindowLookup NumberTheory.SharedEEA

/-- The full ten-bit domain retains 259 valid leaves and 266 necessary fork nodes. -/
lemma p256_tree_counts : (tree 256).forks = 266 ∧
    (tree 256).leafSum (leafIndicator 256) = 259 := by decide

/-- The actual P-256 pruned scan executes 791 Toffolis. -/
lemma p256_toffoli_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (program 256).eventCost = 791 := by
  rw [program_toffoli_count, p256_tree_counts.1, p256_tree_counts.2]

/-- The same original scan has 784 CNOT occurrences. -/
lemma p256_cnot_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (program 256).eventCost = 784 := by
  rw [program_cnot_count, p256_tree_counts.1, p256_tree_counts.2]

/-- The scan's actual default quantum dependence depth is 2107. -/
lemma p256_quantumTime :
    (program 256).evaluatedEventDepth Resource.Event.quantumDuration = 2107 := by
  rw [program_quantumTime, p256_tree_counts.1, p256_tree_counts.2]

/-- All actual selector-fork masks remain charged; every retained Fredkin callback has zero X. -/
lemma p256_singleQubit_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (program 256).eventCost = 532 := by
  rw [program, SelectorFrame.program_event_count]
  simp only [callback_singleQubit_count, SelectorTrie.leafSum,
    SelectorTrie.leafSumAt_const, Nat.mul_zero, Nat.add_zero]
  simp [selectorForkCount, p256_tree_counts.1]

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.SelectionScan

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledSelectionBody

noncomputable section

/-- Actual preparation, scan and full native adjoint retain all original resource occurrences. -/
lemma p256_program_counts :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (program 256).eventCost = 863 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (program 256).eventCost = 984 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
        (program 256).eventCost = 540 := by
  simp only [program, UnitaryCircuit.seq_eventCost,
    AlgorithmGate.algorithmGate_emptyAdjoints_eventCost, ResourcePool.count_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [AddressPreparation.p256_program_counts.1, SelectionScan.p256_toffoli_count]
  · rw [AddressPreparation.p256_program_counts.2.1, SelectionScan.p256_cnot_count]
  · rw [AddressPreparation.p256_program_counts.2.2, SelectionScan.p256_singleQubit_count]

/-- The complete actual prepare/scan/adjoint duration retains both parallel metadata schedules. -/
lemma p256_program_quantumTime_le :
    (program 256).evaluatedEventDepth Resource.Event.quantumDuration ≤ 2301 := by
  have preparation := AddressPreparation.p256_program_quantumTime_le
  simp only [program, UnitaryCircuit.evaluatedEventDepth_seq,
    AlgorithmGate.algorithmGate_emptyAdjoints_quantumTime, SelectionScan.p256_quantumTime]
  omega

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledSelectionBody

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledSelection

noncomputable section

/-- Both selected enables and the complete actual Sign-selection body retain every native gate. -/
lemma p256_program_counts :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (program 256).eventCost = 867 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (program 256).eventCost = 984 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
        (program 256).eventCost = 540 := by
  simp only [program, UnitaryCircuit.seq_eventCost, ControlledFrame.liftProgram_eventCost,
    ResourcePool.count_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [ControlledSelectionEnable.program_toffoli_count,
      ControlledSelectionBody.p256_program_counts.1]
  · rw [(ControlledSelectionEnable.program_other_counts 256).1,
      ControlledSelectionBody.p256_program_counts.2.1]
  · rw [(ControlledSelectionEnable.program_other_counts 256).2,
      ControlledSelectionBody.p256_program_counts.2.2]

/-- The actual selected Sign word retains both enable durations and the full paid body schedule. -/
lemma p256_program_quantumTime_le :
    (program 256).evaluatedEventDepth Resource.Event.quantumDuration ≤ 2305 := by
  have body := ControlledSelectionBody.p256_program_quantumTime_le
  simp only [program, UnitaryCircuit.evaluatedEventDepth_seq,
    ControlledFrame.liftProgram_quantumTime, ControlledSelectionEnable.program_quantumTime]
  omega

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledSelection

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledSignQuotient

noncomputable section

open EncodedBit

private lemma p256_source_counts :
    ((PhaseQuotient.gates 256).map GateSpec.toffoliMultiplicity).sum = 206 ∧
      ((PhaseQuotient.gates 256).map GateSpec.cnotMultiplicity).sum = 40 ∧
      ((PhaseQuotient.gates 256).map GateSpec.xMultiplicity).sum = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← GateSpec.programList_toffoli_count_eq_sum
      (layout := QubitLayout.canonical _) (oracles := .empty),
      GateSpec.programList_eventCost, PhaseQuotient.phaseQuotient_gates_eventCost,
      ← UnitaryCircuit.ofList_eventTrace_eq_eventCost, PhaseQuotient.program_eventTrace]
    simp only [ResourcePool.ofList_append, ResourcePool.count_add]
    rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost, low_pool,
      Addition.HRS.hrsControlledBorrowedIncrement_toffoli_count]
    simp only [ResourcePool.ofList_cons, ResourcePool.ofList_nil, Multiset.add_zero,
      ResourcePool.count_add, ResourcePool.count_singleton, Resource.Event.gate.injEq,
      reduceCtorEq, ite_false, Nat.add_zero, ResourcePool.count_ofList, Nat.zero_add]
    decide
  · rw [← GateSpec.programList_cnot_count_eq_sum
      (layout := QubitLayout.canonical _) (oracles := .empty),
      GateSpec.programList_eventCost, PhaseQuotient.phaseQuotient_gates_eventCost,
      ← UnitaryCircuit.ofList_eventTrace_eq_eventCost, PhaseQuotient.program_eventTrace]
    simp only [ResourcePool.ofList_append, ResourcePool.count_add]
    rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost, low_pool,
      Addition.HRS.hrsControlledBorrowedIncrement_cnot_count]
    simp only [ResourcePool.ofList_cons, ResourcePool.ofList_nil, Multiset.add_zero,
      ResourcePool.count_add, ResourcePool.count_singleton, ite_true, Nat.reduceAdd,
      ResourcePool.count_ofList, List.count_replicate_self, Nat.reduceEqDiff]
    decide
  · rw [← GateSpec.programList_x_count_eq_sum
      (layout := QubitLayout.canonical _) (oracles := .empty),
      GateSpec.programList_eventCost, PhaseQuotient.phaseQuotient_gates_eventCost,
      ← UnitaryCircuit.ofList_eventTrace_eq_eventCost, PhaseQuotient.program_eventTrace]
    simp only [ResourcePool.ofList_append, ResourcePool.count_add]
    rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost, low_pool,
      Addition.HRS.hrsControlledBorrowedIncrement_x_count]
    simp [ResourcePool.count_ofList, List.count_replicate, beq_iff_eq]

private lemma p256_quotient_toffoli_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (ControlledSourceWord.program 256 (PhaseQuotient.gates 256)).eventCost = 864 := by
  rw [ControlledSourceWord.program_toffoli_count,
    p256_source_counts.1, p256_source_counts.2.1]

private lemma p256_quotient_cnot_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (ControlledSourceWord.program 256 (PhaseQuotient.gates 256)).eventCost = 0 := by
  rw [ControlledSourceWord.program_cnot_count, p256_source_counts.2.2]

private lemma p256_quotient_quantumTime :
    (ControlledSourceWord.program 256 (PhaseQuotient.gates 256)).evaluatedEventDepth
      Resource.Event.quantumDuration = 864 := by
  rw [ControlledSourceWord.program_quantumTime,
    p256_source_counts.1, p256_source_counts.2.1, p256_source_counts.2.2]

/-- Both the complete actual Sign scan and selected quotient arithmetic retain their Toffolis. -/
lemma p256_program_toffoli_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (program 256).eventCost = 1731 := by
  rw [program, UnitaryCircuit.seq_eventCost, ResourcePool.count_add,
    ControlledSelection.p256_program_counts.1, p256_quotient_toffoli_count]

/-- Actual CNOTs include the entire address preparation and selected Sign scan. -/
lemma p256_program_cnot_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (program 256).eventCost = 984 := by
  rw [program, UnitaryCircuit.seq_eventCost, ResourcePool.count_add,
    ControlledSelection.p256_program_counts.2.1, p256_quotient_cnot_count]

/-- Every actual single-qubit instruction belongs to the complete paid Sign scan. -/
lemma p256_program_singleQubit_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (program 256).eventCost = 540 := by
  rw [program, UnitaryCircuit.seq_eventCost, ResourcePool.count_add,
    ControlledSelection.p256_program_counts.2.2,
    ControlledSourceWord.program_singleQubit_count, Nat.add_zero]

/-- Serial execution retains the actual native scan schedule and every quotient instruction. -/
lemma p256_program_quantumTime_le :
    (program 256).evaluatedEventDepth Resource.Event.quantumDuration ≤ 3169 := by
  have scan := ControlledSelection.p256_program_quantumTime_le
  rw [program, UnitaryCircuit.evaluatedEventDepth_seq, p256_quotient_quantumTime]
  exact (Nat.add_le_add_right scan 864).trans (by decide)

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledSignQuotient
