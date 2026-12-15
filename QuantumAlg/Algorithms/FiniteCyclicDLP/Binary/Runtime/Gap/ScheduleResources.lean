/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Gap.SlotResources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Gap.FoldResources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Schedule.Native

/-! # Native resources of the fixed-width gap schedule for the supplied order -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution
open scoped BigOperators

noncomputable section

private lemma sum_filter_of_zero {Entry : Type}
    (enabled : Entry → Bool) (charge : Entry → Nat)
    (idle : ∀ entry, enabled entry = false → charge entry = 0) (entries : List Entry) :
    (entries.map charge).sum = ((entries.filter enabled).map charge).sum := by
  induction entries with
  | nil => rfl
  | cons entry tail ih =>
    cases active : enabled entry
    · simp [active, idle entry active, ih]
    · simp [active, ih]

private lemma originalCharge_sum {N width : Nat} (positive : 0 < N)
    (fits : N < 2 ^ (width + 1))
    (source : Fin (OrderExpansion.canonical N positive).gaps → Nat) :
    ((slotPairs width).map (originalAt positive fits source 0)).sum = ∑ gap, source gap := by
  have idle (pair : SlotPair width) (off : activePredicate N pair = false) :
      originalAt positive fits source 0 pair = 0 := by
    simp [originalAt, off]
  rw [sum_filter_of_zero (activePredicate N) _ idle, slotPairs_filter_eq_original positive fits,
    List.map_ofFn]
  simp only [Function.comp_def, originalAt_original, List.sum_ofFn]

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (scratch : SlotScratch ctx width)
    (order zero one : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : Fin (width + 1) → CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CInputRef ctx (.unsignedWord 1))
    (position : Fin (width + 1) ↪ Fin ctx.systemCount)
    (qubit : ∀ index, (ctx.quantumLayout.wire (position index)).dimension = 2)
    (physical : ∀ pair : SlotPair width, OpenRotationPlacement
      (position pair.1) (position pair.2.val) oneBit (readWord (suffix pair.1)))
    (permission : Bool)

/-- The actual Store determines the original active native list and its resource usage. -/
lemma paidGapSlots_native_resources {N : Nat} (positive : 0 < N)
    (fits : N < 2 ^ (width + 1)) (operandLayout : SlotOperandLayout scratch order zero one suffix
      oneBit) (store : Store ctx) (values : SlotValues order zero one suffix oneBit N store) :
    let codeAt := paidScheduleSlot (oracles := oracles) scratch order zero one suffix
      oneBit position qubit physical permission
    let recordAt := paidScheduleSlotRecord (oracles := oracles) scratch order zero one
      suffix oneBit position qubit physical permission
    let schedule := paidGapSlots (oracles := oracles) scratch order zero one suffix oneBit
      position qubit physical permission
    let expansion := OrderExpansion.canonical N positive
    let path := (slotFoldRecord codeAt recordAt (slotPairs width) store).2
    ResourcePool.count (.gate (model := ScheduleModel width oracles) .singleQubit)
      (schedule.resourcePool path) =
        Finset.univ.sum (fun gap : Fin expansion.gaps =>
          (if gap.val = 0 then 1 else 4) + 4 * gapWidth expansion gap) ∧
    ResourcePool.count (.gate (model := ScheduleModel width oracles) .cnot)
      (schedule.resourcePool path) =
        Finset.univ.sum (fun gap : Fin expansion.gaps =>
          (if gap.val = 0 then 0 else 2) + gapWidth expansion gap) ∧
    schedule.quantumTime path ≤
      Finset.univ.sum (fun gap : Fin expansion.gaps =>
        (if gap.val = 0 then 1 else 5) + 3 * gapWidth expansion gap) := by
  intro codeAt recordAt schedule
  let expansion := OrderExpansion.canonical N positive
  let single (gap : Fin expansion.gaps) :=
    (if gap.val = 0 then 1 else 4) + 4 * gapWidth expansion gap
  let cnot (gap : Fin expansion.gaps) :=
    (if gap.val = 0 then 0 else 2) + gapWidth expansion gap
  let time (gap : Fin expansion.gaps) :=
    (if gap.val = 0 then 1 else 5) + 3 * gapWidth expansion gap
  let allowed := SlotValues order zero one suffix oneBit N
  have preserves (pair : SlotPair width) (current : Store ctx) (valid : allowed current) :
      allowed (recordAt pair current).1 :=
    paidSlot_slotValues scratch order zero one suffix oneBit position qubit pair.1
      pair.2.val pair.2.property (physical pair) N current valid operandLayout.orderFree
      operandLayout.zeroFree operandLayout.oneFree operandLayout.oneBitFree
      operandLayout.suffixFree permission
  have charge (pair : SlotPair width) (current : Store ctx) (valid : allowed current) :
      let path := (recordAt pair current).2
      ResourcePool.count (.gate (model := ScheduleModel width oracles) .singleQubit)
        ((codeAt pair).resourcePool path) =
        originalAt positive fits single 0 pair ∧
      ResourcePool.count (.gate (model := ScheduleModel width oracles) .cnot)
        ((codeAt pair).resourcePool path) =
        originalAt positive fits cnot 0 pair ∧
      (codeAt pair).quantumTime path ≤ originalAt positive fits time 0 pair := by
    have resources := paidSlot_resources (oracles := oracles) scratch order zero one suffix
      oneBit position qubit pair (physical pair) permission current
    cases active : activePredicate N pair with
    | false =>
      have off := (paidGap_active (oracles := oracles) scratch order zero one suffix oneBit pair
        permission current operandLayout valid).trans active
      have idle := resources.1 off
      simpa only [codeAt, recordAt, paidScheduleSlot, paidScheduleSlotRecord,
        physicalSlotRecord, originalAt,
        active, Bool.false_eq_true, dite_false] using
        And.intro (idle.1 .singleQubit) (And.intro (idle.1 .cnot) idle.2.le)
    | true =>
      let gap := Classical.choose (active_has_original positive fits pair active)
      have same : pair = originalGapPair positive fits gap :=
        (Classical.choose_spec (active_has_original positive fits pair active)).symm
      obtain ⟨enabled, firstFlag, _⟩ := paidSlot_originalGap_inputs (oracles := oracles)
        scratch order zero one suffix oneBit pair permission current positive fits gap
        operandLayout valid same
      have effective := resources.2 enabled
      have gapSpan : pair.2.val.val - pair.1.val = gapWidth expansion gap := by
        rw [same]
        rfl
      have firstEquals : (((slotSelectorRecord
          (model := ScheduleModel width oracles) scratch order zero one suffix oneBit pair.1
          pair.2.val pair.2.property current permission).1).read (firstChoice scratch)).toBool =
          decide (gap.val = 0) := firstFlag
      dsimp only at effective
      rw [firstEquals, gapSpan] at effective
      simpa [codeAt, recordAt, paidScheduleSlot, paidScheduleSlotRecord,
        physicalSlotRecord, originalAt,
        active, gap, single, cnot, time] using effective
  exact ⟨(slotFold_record_count codeAt recordAt allowed preserves (.gate .singleQubit)
    (originalAt positive fits single 0) (fun pair current valid => (charge pair current valid).1)
    (slotPairs width) store values).trans (originalCharge_sum positive fits single),
    (slotFold_record_count codeAt recordAt allowed preserves (.gate .cnot)
      (originalAt positive fits cnot 0) (fun pair current valid => (charge pair current valid).2.1)
      (slotPairs width) store values).trans (originalCharge_sum positive fits cnot),
    (slotFold_record_quantumTime_le codeAt recordAt allowed preserves
      (originalAt positive fits time 0) (fun pair current valid => (charge pair current valid).2.2)
      (slotPairs width) store values).trans_eq (originalCharge_sum positive fits time)⟩

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
