/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting.Bounds
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Selection
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Phase.Quotient.Gates
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.SourceWord.Polynomial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Template.Resources.Polynomial
import all QuantumAlg.Primitives.MAU.Addition.HRS.Bridge.Resources
import all QuantumAlg.Components.GateModel.Algorithm.Resources

/-! # Independent resources of actual paid Sign selection and quotient updates -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.AddressPreparation

noncomputable section
open EncodedBit NumberTheory.SharedEEA

lemma actual_address_card (width : Nat) :
    (program width).eventCost.card ≤ 15 * (width + 1) + 6 := by
  have copyCard : (AddressCopy.program width).eventCost.card = ScanMetadata.addressWidth width := by
    rw [AlgorithmGate.algorithmGate_unitaryEventCost_card, (copy_counts width).1,
      (copy_counts width).2.1, (copy_counts width).2.2]
    omega
  have additionCard := congrArg Multiset.card (addition_pool width)
  have prefixCard := congrArg Multiset.card (prefix_pool width)
  rw [Addition.TTK.ttkLowRipple_event_count] at additionCard prefixCard
  have phaseCard : (AddressPhase.program width).eventCost.card = 3 := by
    rw [AlgorithmGate.algorithmGate_unitaryEventCost_card, (phase_counts width).1,
      (phase_counts width).2.1, (phase_counts width).2.2]
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  have address : ScanMetadata.addressWidth width ≤ width + 1 := by
    change width.size + 1 ≤ width + 1; omega
  simp only [program, UnitaryCircuit.seq_eventCost, Multiset.card_add]
  omega

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.AddressPreparation

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.SelectionScan

noncomputable section
open EncodedBit WindowLookup NumberTheory.SharedEEA

private lemma actual_single_bound (width : Nat) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (program width).eventCost ≤ 2 * 2 ^ ScanMetadata.addressWidth width := by
  rw [program, SelectorFrame.program_event_count]
  have forkCount : selectorForkCount .empty (.gate .singleQubit) = 2 := by
    simp [selectorForkCount]
  rw [forkCount]
  have forks := SelectorTrie.forks_add_one_le_pow (tree width)
  have leaves := SelectorTrie.leafSum_le_pow (tree width)
    (fun label => ResourcePool.count (model := .quantum AlgorithmGate.model .empty)
      (.gate .singleQubit) (callback width label).eventCost) 0
    (fun label => (callback_singleQubit_count width label).le)
  omega

lemma actual_scan_card (width : Nat) :
    (program width).eventCost.card ≤ 32 * (width + 1) := by
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card]
  have single := actual_single_bound width
  have toffoli := program_toffoli_count width
  have cnot := program_cnot_count width
  have forks := SelectorTrie.forks_add_one_le_pow (tree width)
  have leaves := SelectorTrie.leafSum_le_pow (tree width) (leafIndicator width) 1
    (fun label => by unfold leafIndicator; split_ifs <;> omega)
  have power := ArithmeticTemplate.power_address width
  omega

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.SelectionScan

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledSelectionBody

noncomputable section

lemma actual_body_card (width : Nat) :
    (program width).eventCost.card ≤ 62 * (width + 1) + 12 := by
  have prepare := AddressPreparation.actual_address_card width
  have scan := SelectionScan.actual_scan_card width
  simp only [program, UnitaryCircuit.seq_eventCost,
    AlgorithmGate.algorithmGate_emptyAdjoints_eventCost, Multiset.card_add]
  omega

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledSelectionBody

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledSelection

noncomputable section

lemma actual_selection_card (width : Nat) :
    (program width).eventCost.card ≤ 62 * (width + 1) + 16 := by
  have body := ControlledSelectionBody.actual_body_card width
  have enable : (ControlledSelectionEnable.program width).eventCost.card = 2 := rfl
  simp only [program, UnitaryCircuit.seq_eventCost, ControlledFrame.liftProgram_eventCost,
    Multiset.card_add, enable]
  omega

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledSelection

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledSignQuotient

noncomputable section
open EncodedBit

private lemma low_trace_length (width : Nat) :
    (LowShiftIncrement.program width).eventTrace.length ≤ 28 * width.size := by
  have actual := Addition.HRS.hrsControlledBorrowedIncrement_event_count_le width.size
  rw [← low_pool width] at actual
  have trace := congrArg Multiset.card
    (UnitaryCircuit.ofList_eventTrace_eq_eventCost (LowShiftIncrement.program width))
  simp only [ResourcePool.ofList, Multiset.coe_card] at trace
  exact trace.trans_le actual

private lemma quotient_length (width : Nat) :
    (PhaseQuotient.gates width).length ≤ 30 * width + 4 := by
  have trace := congrArg List.length (PhaseQuotient.phaseQuotient_gates_trace width)
  simp only [List.length_map] at trace
  rw [PhaseQuotient.program_eventTrace_length] at trace
  have low := low_trace_length width
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

lemma actual_sign_quotient_card (width : Nat) :
    (program width).eventCost.card ≤ 242 * width + 102 := by
  have scan := ControlledSelection.actual_selection_card width
  have quotient := ControlledSourceWord.source_card_bound width (PhaseQuotient.gates width)
  have length := quotient_length width
  rw [program, UnitaryCircuit.seq_eventCost, Multiset.card_add]
  omega

lemma actual_sign_quotient_time (width : Nat) :
    (program width).evaluatedEventDepth Resource.Event.quantumDuration ≤ 242 * width + 102 :=
  (UnitaryCircuit.actual_quantumTime_le_card _).trans (actual_sign_quotient_card width)

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledSignQuotient
