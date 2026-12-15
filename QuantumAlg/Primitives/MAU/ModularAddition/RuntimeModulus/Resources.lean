/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.ModularAddition.RuntimeModulus.Native

/-!
# Native resources of padded register-modulus addition

The independent formulas below count the actual serial primitive list. The
borrowed lowering bit is already live in its physical frame and restored by
the same instructions. Runtime classical load/unload is a separate program
and contributes its own paid X gates.
-/

namespace QuantumAlg.MAU.ModularAddition.RuntimeModulus

noncomputable section

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding
open QuantumAlg.MAU.Addition QuantumAlg.MAU.Addition.TTK

lemma liftOverflow_events (n : Nat) (gates : List (GateSpec (overflowEncoding n))) :
    (liftOverflow n gates).map (GateSpec.event .empty) = gates.map (GateSpec.event .empty) := by
  rw [liftOverflow, map_event_prodLeft, map_event_prodRight]

lemma liftBase_events (n : Nat) (gates : List (GateSpec (TTK.encoding n))) :
    (liftBase n gates).map (GateSpec.event .empty) = gates.map (GateSpec.event .empty) := by
  rw [liftBase, liftOverflow_events]
  erw [map_event_prodLeft]

lemma low_counts (n : Nat) (hn : 2 ≤ n) :
    ((lowRippleGates n).map toffoliMultiplicity).sum = 2*n-2 ∧
      ((lowRippleGates n).map cnotMultiplicity).sum = 5*n-6 ∧
      ((lowRippleGates n).map xMultiplicity).sum = 0 := by
  have old := ttkLowRipple_gate_counts_of_two_le n hn
  rw [lowRippleProgram, programList_cnot_count_eq_sum, programList_toffoli_count_eq_sum] at old
  refine ⟨old.2, old.1, ?_⟩
  have counts := ttkLowRipple_native_count n (.gate .singleQubit)
  rw [lowRippleProgram, programList_x_count_eq_sum] at counts
  simpa using counts

lemma comparison_counts (n : Nat) (hn : 2 ≤ n) :
    ((comparisonGates n).map toffoliMultiplicity).sum = 4*n-3 ∧
      ((comparisonGates n).map cnotMultiplicity).sum = 10*n-11 := by
  have old := ttkComparison_resources_of_two_le n hn
  rw [comparisonProgram, programList_cnot_count_eq_sum, programList_toffoli_count_eq_sum] at old
  exact ⟨old.2.1, old.1⟩

lemma correction_counts (n : Nat) (hn : 2 ≤ n) :
    ((correctionGates n).map toffoliMultiplicity).sum = 13*n-14 ∧
      ((correctionGates n).map cnotMultiplicity).sum = 0 := by
  have old := low_counts n hn
  have st := sum_toffoliMultiplicity_eq_of_events_eq .empty (liftBase_events n (subtractionGates n))
  have sc := sum_cnotMultiplicity_eq_of_events_eq .empty (liftBase_events n (subtractionGates n))
  have sx := sum_xMultiplicity_eq_of_events_eq .empty (liftBase_events n (subtractionGates n))
  simp only [subtractionGates, List.map_reverse, List.sum_reverse] at st sc sx
  constructor
  · unfold correctionGates
    erw [listWithDirtyControl_toffoliMultiplicity_sum]
    simp only [subtractionGates]
    omega
  · unfold correctionGates
    erw [listWithDirtyControl_cnotMultiplicity_sum]
    simp only [subtractionGates]
    omega


lemma native_axis_sum {Data : Type} {E : BinaryLabelEncoding Data}
    (gates : List (GateSpec E)) :
    (gates.map xMultiplicity).sum + (gates.map cnotMultiplicity).sum +
      (gates.map toffoliMultiplicity).sum = gates.length := by
  induction gates with
  | nil => rfl
  | cons gate rest ih =>
      cases gate <;> simp only [List.map_cons, List.sum_cons, List.length_cons,
        xMultiplicity, cnotMultiplicity, toffoliMultiplicity] <;> omega

lemma comparison_x_zero (n : Nat) :
    ((comparisonGates n).map xMultiplicity).sum = 0 := by
  have actual := ttkComparison_native_count n (.gate .singleQubit)
  rw [ttkOverflow_native_count, ttkLowRipple_native_count] at actual
  rw [comparisonProgram, programList_x_count_eq_sum] at actual
  simpa using actual

lemma correction_x_zero (n : Nat) :
    ((correctionGates n).map xMultiplicity).sum = 0 := by
  unfold correctionGates
  erw [listWithDirtyControl_xMultiplicity_sum]

lemma swap_x_zero (n : Nat) : ((swapPA n).map xMultiplicity).sum = 0 := by
  have t := EncodedBit.Word.swapGates_toffoliMultiplicity_sum
    (⟨pbit n⟩ : EncodedBit.Word (encoding n) n) ⟨abit n⟩ (p_a_separate n)
  have c := EncodedBit.Word.swapGates_cnotMultiplicity_sum
    (⟨pbit n⟩ : EncodedBit.Word (encoding n) n) ⟨abit n⟩ (p_a_separate n)
  have size := EncodedBit.Word.swapGates_length
    (⟨pbit n⟩ : EncodedBit.Word (encoding n) n) ⟨abit n⟩ (p_a_separate n)
  have all := native_axis_sum (swapPA n)
  change ((swapPA n).map toffoliMultiplicity).sum = 0 at t
  change ((swapPA n).map cnotMultiplicity).sum = 3*n at c
  change (swapPA n).length = 3*n at size
  omega

/-- The actual fixed body has one X operation for its clean reduction flag. -/
lemma body_x_count (n : Nat) (hn : 2 ≤ n) :
    ((body n).map xMultiplicity).sum = 1 := by
  have low := (low_counts n hn).2.2
  have cmp := comparison_x_zero n
  have correction := correction_x_zero n
  have swapped := swap_x_zero n
  simp only [body, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, xMultiplicity_x,
    sum_xMultiplicity_eq_of_events_eq .empty (liftBase_events n (lowRippleGates n)),
    sum_xMultiplicity_eq_of_events_eq .empty (liftOverflow_events n (comparisonGates n))]
  omega

/-- Exact native counts come from the actual padded body, with no modulus parameter. -/
lemma body_native_counts (n : Nat) (hn : 2 ≤ n) :
    ((body n).map toffoliMultiplicity).sum = 23 * n - 22 ∧
      ((body n).map cnotMultiplicity).sum = 31 * n - 28 := by
  have low := low_counts n hn
  have cmp := comparison_counts n hn
  have correction := correction_counts n hn
  have swT := EncodedBit.Word.swapGates_toffoliMultiplicity_sum
    (⟨pbit n⟩ : EncodedBit.Word (encoding n) n) ⟨abit n⟩ (p_a_separate n)
  have swC := EncodedBit.Word.swapGates_cnotMultiplicity_sum
    (⟨pbit n⟩ : EncodedBit.Word (encoding n) n) ⟨abit n⟩ (p_a_separate n)
  change ((swapPA n).map toffoliMultiplicity).sum = 0 at swT
  change ((swapPA n).map cnotMultiplicity).sum = 3 * n at swC
  simp only [body, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, toffoliMultiplicity_x,
    cnotMultiplicity_x,
    sum_toffoliMultiplicity_eq_of_events_eq .empty (liftBase_events n (lowRippleGates n)),
    sum_cnotMultiplicity_eq_of_events_eq .empty (liftBase_events n (lowRippleGates n)),
    sum_toffoliMultiplicity_eq_of_events_eq .empty (liftOverflow_events n (comparisonGates n)),
    sum_cnotMultiplicity_eq_of_events_eq .empty (liftOverflow_events n (comparisonGates n))]
  omega

/-- The zero original width is the real one-bit padded circuit. -/
lemma body_one_counts :
    ((body 1).map toffoliMultiplicity).sum = 3 ∧
      ((body 1).map cnotMultiplicity).sum = 11 ∧
        ((body 1).map xMultiplicity).sum = 1 := by
  decide

/-- Independent closed Toffoli budget, including zero original width. -/
def toffoliBudget (w : Nat) : Nat := if w = 0 then 3 else 23 * w + 1

/-- Independent closed CNOT budget, including zero original width. -/
def cnotBudget (w : Nat) : Nat := if w = 0 then 11 else 31 * w + 3

/-- Independent closed native event/depth budget for the serial quantum body. -/
def depthBudget (w : Nat) : Nat := if w = 0 then 15 else 54 * w + 5

/-- Physical resident qubit budget for three padded words and two real work bits. -/
def residentBudget (w : Nat) : Nat := 3 * w + 5

lemma padded_native_counts (w : Nat) :
    ((body (w + 1)).map toffoliMultiplicity).sum = toffoliBudget w ∧
      ((body (w + 1)).map cnotMultiplicity).sum = cnotBudget w ∧
        ((body (w + 1)).map xMultiplicity).sum = 1 := by
  by_cases zero : w = 0
  · subst w
    exact body_one_counts
  · have big : 2 ≤ w + 1 := by omega
    have counts := body_native_counts (w + 1) big
    have single := body_x_count (w + 1) big
    simp only [toffoliBudget, cnotBudget, ite_eq_right zero]
    exact ⟨by omega, by omega, single⟩

/-- Every actual unitary event and serial quantum step comes from this same native list. -/
lemma program_resources (w : Nat) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (program (w + 1)).eventCost = toffoliBudget w ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (program (w + 1)).eventCost = cnotBudget w ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
        (program (w + 1)).eventCost = 1 ∧
      (program (w + 1)).eventCost.card = depthBudget w ∧
      (program (w + 1)).evaluatedEventDepth Resource.Event.quantumDuration = depthBudget w ∧
      (encoding (w + 1)).width = residentBudget w := by
  have counts := padded_native_counts w
  have total := native_axis_sum (body (w + 1))
  have depth : (body (w + 1)).length = depthBudget w := by
    by_cases zero : w = 0
    · subst w
      change (body 1).length = 15
      decide
    · simp only [toffoliBudget, cnotBudget, depthBudget, ite_eq_right zero] at counts ⊢
      omega
  simp only [program, programList_toffoli_count_eq_sum, programList_cnot_count_eq_sum,
    programList_x_count_eq_sum, programList_eventCost_card, programList_quantumTime]
  exact ⟨counts.1, counts.2.1, counts.2.2, depth, depth,
    by rw [body_width]; simp only [residentBudget]; omega⟩

lemma resources_256 :
    toffoliBudget 256 = 5889 ∧ cnotBudget 256 = 7939 ∧
      depthBudget 256 = 13829 ∧ residentBudget 256 = 773 := by
  norm_num [toffoliBudget, cnotBudget, depthBudget, residentBudget]

end

end QuantumAlg.MAU.ModularAddition.RuntimeModulus
