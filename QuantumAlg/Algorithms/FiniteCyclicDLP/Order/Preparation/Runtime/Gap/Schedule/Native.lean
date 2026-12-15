/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Schedule.Operators
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot.Exact

/-! # All paid slots preserve the caller Store operands and compose in original order -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

section Original

variable {N width : Nat} (positive : 0 < N) (fits : N < 2 ^ (width + 1))

private lemma originalGapPair_injective : Function.Injective (originalGapPair positive fits) := by
  intro first second same
  apply Fin.ext
  have lower := congrArg (fun pair : SlotPair width => pair.1.val) same
  let expansion := OrderExpansion.canonical N positive
  change expansion.ell (leftIndex expansion first) = expansion.ell (leftIndex expansion second)
    at lower
  exact congrArg (fun index : Fin expansion.count => index.val)
    (expansion.ell_strict.injective lower)

private lemma active_has_original (pair : SlotPair width)
    (active : activePredicate N pair = true) :
    ∃ gap, originalGapPair positive fits gap = pair := by
  have member : pair ∈ (slotPairs width).filter (activePredicate N) :=
    List.mem_filter.mpr ⟨mem_slotPairs pair, active⟩
  rw [slotPairs_filter_eq_original positive fits] at member
  exact List.mem_ofFn.mp member

private def originalAt {Operator : Type} (source : Fin
      (OrderExpansion.canonical N positive).gaps → Operator) (idle : Operator)
    (pair : SlotPair width) : Operator :=
  if active : activePredicate N pair = true then
    source (Classical.choose (active_has_original positive fits pair active))
  else idle

private lemma originalAt_original {Operator : Type}
    (source : Fin (OrderExpansion.canonical N positive).gaps → Operator) (idle : Operator)
    (gap : Fin (OrderExpansion.canonical N positive).gaps) :
    originalAt positive fits source idle (originalGapPair positive fits gap) = source gap := by
  have member : originalGapPair positive fits gap ∈
      List.ofFn (originalGapPair positive fits) := List.mem_ofFn.mpr ⟨gap, rfl⟩
  rw [← slotPairs_filter_eq_original positive fits] at member
  have active := (List.mem_filter.mp member).2
  unfold originalAt
  rw [dite_eq_left active]
  apply congrArg source
  apply originalGapPair_injective positive fits
  exact Classical.choose_spec (active_has_original positive fits _ active)

end Original

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (scratch : SlotScratch ctx width)
    (order zero one : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : Fin (width + 1) → CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CInputRef ctx (.unsignedWord 1))
    (position : Fin (width + 1) ↪ Fin ctx.systemCount)
    (qubit : ∀ index, (ctx.quantumLayout.wire (position index)).dimension = 2)
    (physical : ∀ pair : SlotPair width, OpenRotationPlacement
      (position pair.1) (position pair.2.val) oneBit (readWord (suffix pair.1)))
    (environment : oracles.Interpretation) (permission : Bool)

private def paidScheduleSlotOperator (pair : SlotPair width) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  paidSlotOperator scratch order zero one suffix oneBit position qubit pair.1 pair.2.val
    pair.2.property (physical pair) environment store permission

/-- Every original stage acts once, in order, on the same live borrowed order and paid suffixes. -/
lemma paidGapSlots_eq_original_word {N : Nat} (positive : 0 < N)
    (fits : N < 2 ^ (width + 1))
    (layout : SlotOperandLayout scratch order zero one suffix oneBit)
    (store : Store ctx) (values : SlotValues order zero one suffix oneBit N store) :
    let expansion := OrderExpansion.canonical N positive
    let source (gap : Fin expansion.gaps) :=
      nativeGapAt position qubit (originalGapPair positive fits gap) environment
        (sourceAngle expansion gap) (decide (gap.val = 0))
    let slotCode := paidScheduleSlot (oracles := oracles) scratch order zero one suffix
      oneBit position qubit physical permission
    let slotRecord := paidScheduleSlotRecord (oracles := oracles) scratch order zero one
      suffix oneBit position qubit physical permission
    let slotOperator := paidScheduleSlotOperator scratch order zero one suffix oneBit
      position qubit physical environment permission
    slotFoldOperator slotCode slotRecord slotOperator (slotPairs width) store =
      (List.ofFn source).foldr (fun item later => later * item) 1 := by
  intro expansion source slotCode slotRecord slotOperator
  let expected := originalAt positive fits source 1
  let allowed := SlotValues order zero one suffix oneBit N
  have preserves (pair : SlotPair width) (current : Store ctx) (valid : allowed current) :
      allowed (slotRecord pair current).1 :=
    paidSlot_slotValues scratch order zero one suffix oneBit position qubit pair.1
      pair.2.val pair.2.property (physical pair) N current valid layout.orderFree layout.zeroFree
      layout.oneFree layout.oneBitFree layout.suffixFree permission
  have arm (pair : SlotPair width) (current : Store ctx) (valid : allowed current) :
      slotOperator pair current = if activePredicate N pair then expected pair else 1 := by
    cases active : activePredicate N pair with
    | false =>
      rw [ite_eq_right (by decide : false ≠ true)]
      exact paidSlot_operator_inactive scratch order zero one suffix oneBit position qubit
        pair (physical pair) permission current environment layout valid active
    | true =>
      rw [ite_eq_left rfl]
      unfold expected originalAt
      rw [dite_eq_left active]
      let gap := Classical.choose (active_has_original positive fits pair active)
      have same := (Classical.choose_spec (active_has_original positive fits pair active)).symm
      have actual := paidSlot_operator_originalGap scratch order zero one suffix oneBit
        position qubit pair (physical pair) permission current environment positive fits gap
        layout valid same
      refine actual.trans ?_
      unfold source
      exact congrArg (fun samePair => nativeGapAt position qubit samePair environment
        (sourceAngle expansion gap) (decide (gap.val = 0))) same
  rw [slotFoldOperator_eq_original_order slotCode slotRecord slotOperator expected allowed
    positive fits preserves arm store values]
  have matched : (List.ofFn (originalGapPair positive fits)).map expected = List.ofFn source := by
    rw [List.map_ofFn]
    congr 1
    funext gap
    exact originalAt_original positive fits source 1 gap
  calc
    _ = ((List.ofFn (originalGapPair positive fits)).map expected).foldr
        (fun item later => later * item) 1 := by simp only [List.foldr_map]
    _ = _ := congrArg (fun word => word.foldr (fun item later => later * item) 1) matched

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
