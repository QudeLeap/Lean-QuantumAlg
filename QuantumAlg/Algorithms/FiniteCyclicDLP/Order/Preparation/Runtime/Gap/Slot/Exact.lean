/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Schedule.Order
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot.Placement
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot.Selection

/-! # The actual paid gap operands select the old stage at its two physical endpoints -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (scratch : SlotScratch ctx width)
    (order zero one : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : Fin (width + 1) → CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CInputRef ctx (.unsignedWord 1))

/-- Native scratch writes preserve the scan operands and the two independent branch flags. -/
structure SlotOperandLayout : Prop where
  orderFree : scratch.FreshFor order
  zeroFree : scratch.FreshFor zero
  oneFree : scratch.FreshFor one
  oneBitFree : scratch.FreshFor oneBit
  suffixFree : ∀ index, scratch.FreshFor (readWord (suffix index))
  upperLimitFree : scratch.gap.limit.key ∉ (upperChoice scratch).storageKeys
  upperResidueFree : scratch.gap.residue.key ∉ (upperChoice scratch).storageKeys
  upperSelectedFree : scratch.gap.selected.key ∉ (upperChoice scratch).storageKeys
  firstLimitFree : scratch.gap.limit.key ∉ (firstChoice scratch).storageKeys
  firstResidueFree : scratch.gap.residue.key ∉ (firstChoice scratch).storageKeys
  firstSelectedFree : scratch.gap.selected.key ∉ (firstChoice scratch).storageKeys
  firstLowFree : scratch.upperLow.key ∉ (firstChoice scratch).storageKeys
  firstUpperFree : scratch.upperSet.key ∉ (firstChoice scratch).storageKeys

variable (position : Fin (width + 1) ↪ Fin ctx.systemCount)
    (qubit : ∀ index, (ctx.quantumLayout.wire (position index)).dimension = 2)
    (pair : SlotPair width)

private abbrev SlotPair.lower (pair : SlotPair width) : Fin (width + 1) := pair.1

private abbrev SlotPair.upper (pair : SlotPair width) : Fin (width + 1) := pair.2.val

private lemma SlotPair.ordered (pair : SlotPair width) : pair.lower < pair.upper :=
  pair.2.property

private def sourceGapPorts : Fin 2 ↪ Fin ctx.systemCount where
  toFun := ![position pair.upper, position pair.lower]
  inj' := by
    have different : position pair.upper ≠ position pair.lower :=
      fun same => (ne_of_lt pair.ordered) (position.injective same).symm
    intro left right same
    fin_cases left <;> fin_cases right <;> simp_all

include qubit in
private lemma sourceGapDims (port : Fin 2) :
    (Gate.OpenControl.layout.wire port).dimension =
      (ctx.quantumLayout.wire (sourceGapPorts position pair port)).dimension := by
  fin_cases port
  · exact (qubit pair.upper).symm
  · exact (qubit pair.lower).symm

/-- The old stage consists of the same ordered open H word after either native rotation. -/
def nativeGapAt (environment : oracles.Interpretation) (angle : Real) (first : Bool) :
    UnitaryOperator ctx.register :=
  (gapHadamards (oracles := oracles) position qubit
    pair.lower pair.upper pair.ordered).matrix environment *
    (if first then
      (Gate.singleQubitAt ctx.quantumLayout oracles (rotYOp angle) (position pair.upper)
        (qubit pair.upper)).matrix environment
    else
      UnitaryCircuit.operatorAt Gate.OpenControl.layout ctx.quantumLayout
        (sourceGapPorts position pair) (sourceGapDims position qubit pair)
        ((Gate.OpenControl.rotYRight oracles angle).matrix environment))

variable (permission : Bool) (store : Store ctx)

private def selectedStore (permit : Bool) (input : Store ctx) : Store ctx :=
  (slotSelectorRecord (model := NativeModel width oracles) scratch order zero one suffix oneBit
    pair.lower pair.upper pair.ordered input permit).1

private lemma paidGap_active {N : Nat}
    (layout : SlotOperandLayout scratch order zero one suffix oneBit)
    (values : SlotValues order zero one suffix oneBit N store) :
    let next := selectedStore (oracles := oracles) scratch order zero one suffix oneBit pair
      permission store
    (next.read (gapChoice scratch.gap)).toBool = activePredicate N pair := by
  dsimp only
  rw [selectedStore, slotSelector_sameStore (model := NativeModel width oracles)]
  exact slotSelector_active (model := NativeModel width oracles) scratch order zero one suffix
    oneBit pair.lower pair.upper pair.ordered store N (values.suffixValue pair.lower)
    (values.suffixValue pair.upper) values.oneValue
    values.oneBitValue (layout.suffixFree pair.lower) (layout.suffixFree pair.upper) layout.oneFree
    layout.oneBitFree layout.upperLimitFree layout.upperResidueFree layout.upperSelectedFree

/-- All real inactive branches leave the native quantum action equal to identity. -/
lemma paidSlot_operator_inactive
    (physical : OpenRotationPlacement (position pair.lower) (position pair.upper)
      oneBit (readWord (suffix pair.lower)))
    (permission : Bool) (store : Store ctx) (environment : oracles.Interpretation) {N : Nat}
    (layout : SlotOperandLayout scratch order zero one suffix oneBit)
    (values : SlotValues order zero one suffix oneBit N store)
    (inactive : activePredicate N pair = false) :
    paidSlotOperator scratch order zero one suffix oneBit position qubit
      pair.lower pair.upper pair.ordered physical environment store permission = 1 :=
  paidSlot_idle scratch order zero one suffix oneBit position qubit
    pair.lower pair.upper pair.ordered physical permission store environment
    ((paidGap_active (oracles := oracles) scratch order zero one suffix oneBit pair permission
      store layout values).trans inactive)

/-- A paid active slot retains the source flag order, unit numerator and exact denominator. -/
lemma paidSlot_originalGap_inputs (permission : Bool) (store : Store ctx) {N : Nat}
    (positive : 0 < N) (fits : N < 2 ^ (width + 1))
    (gap : Fin (OrderExpansion.canonical N positive).gaps)
    (layout : SlotOperandLayout scratch order zero one suffix oneBit)
    (values : SlotValues order zero one suffix oneBit N store)
    (same : pair = originalGapPair positive fits gap) :
    let next := selectedStore (oracles := oracles) scratch order zero one suffix oneBit pair
      permission store
    (next.read (gapChoice scratch.gap)).toBool = true ∧
      (next.read (firstChoice scratch)).toBool = decide (gap.val = 0) ∧
      (next.read oneBit).toNat = 1 ∧
      (next.read (readWord (suffix pair.lower))).toNat =
        denominator (OrderExpansion.canonical N positive) gap := by
  intro next
  let expansion := OrderExpansion.canonical N positive
  have atLower : expansion.ell (leftIndex expansion gap) = pair.lower.val :=
    (congrArg (fun slot : SlotPair width => slot.1.val) same).symm
  have atUpper : expansion.ell (rightIndex expansion gap) = pair.upper.val :=
    (congrArg (fun slot : SlotPair width => slot.2.val.val) same).symm
  have activeMath := (activeSlot_iff_originalGap positive pair.ordered).mpr
    ⟨gap, atLower, atUpper⟩
  have enabled : (next.read (gapChoice scratch.gap)).toBool = true := by
    dsimp only [next]
    rw [paidGap_active (oracles := oracles) scratch order zero one suffix oneBit pair permission
      store layout values]
    unfold activePredicate
    simp only [decide_eq_true activeMath.1, activeMath.2, Bool.and_self]
  have first : (next.read (firstChoice scratch)).toBool =
      decide (gap.val = 0) := by
    dsimp only [next]
    rw [selectedStore, slotSelector_sameStore (model := NativeModel width oracles)]
    have flag := slotSelector_first (model := NativeModel width oracles) scratch order zero one
      suffix oneBit pair.lower pair.upper pair.ordered store N values.orderValue values.zeroValue
      layout.orderFree.limit
      layout.zeroFree.limit layout.zeroFree.residue layout.firstLimitFree layout.firstResidueFree
      layout.firstSelectedFree layout.firstLowFree layout.firstUpperFree
    rw [flag]
    rw [decide_eq_decide, ← atLower]
    exact originalGap_first_iff positive gap
  have nextValues : SlotValues order zero one suffix oneBit N next := by
    dsimp only [next]
    rw [selectedStore, slotSelector_sameStore (model := NativeModel width oracles)]
    exact slotSelector_slotValues (model := NativeModel width oracles) order zero one suffix
      oneBit scratch pair.lower pair.upper pair.ordered N store values layout.orderFree
      layout.zeroFree layout.oneFree
      layout.oneBitFree layout.suffixFree
  have divisor : (next.read (readWord (suffix pair.lower))).toNat =
      denominator expansion gap := by
    rw [nextValues.suffixValue pair.lower, ← atLower]
    rfl
  exact ⟨enabled, first, nextValues.oneBitValue, divisor⟩

/-- Both real active arms have exactly the old original-angle rotation and native H word. -/
lemma paidSlot_operator_originalGap
    (physical : OpenRotationPlacement (position pair.lower) (position pair.upper)
      oneBit (readWord (suffix pair.lower)))
    (permission : Bool) (store : Store ctx) (environment : oracles.Interpretation) {N : Nat}
    (positive : 0 < N) (fits : N < 2 ^ (width + 1))
    (gap : Fin (OrderExpansion.canonical N positive).gaps)
    (layout : SlotOperandLayout scratch order zero one suffix oneBit)
    (values : SlotValues order zero one suffix oneBit N store) :
    let actual := originalGapPair positive fits gap
    (same : pair = actual) →
      paidSlotOperator scratch order zero one suffix oneBit position qubit
        pair.lower pair.upper pair.ordered physical environment store permission =
        nativeGapAt position qubit pair environment
          (sourceAngle (OrderExpansion.canonical N positive) gap) (decide (gap.val = 0)) := by
  dsimp only
  intro same
  let next := selectedStore (oracles := oracles) scratch order zero one suffix oneBit pair
    permission store
  let expansion := OrderExpansion.canonical N positive
  obtain ⟨enabled, first, numerator, divisor⟩ :=
    paidSlot_originalGap_inputs (oracles := oracles) scratch order zero one suffix oneBit
      pair permission store positive fits gap layout values same
  by_cases isFirst : gap.val = 0
  · simp only [nativeGapAt, decide_eq_true isFirst, ↓reduceIte]
    exact paidSlot_first scratch order zero one suffix oneBit position qubit
      pair.lower pair.upper pair.ordered physical permission store environment
      enabled (first.trans (decide_eq_true isFirst))
      expansion gap numerator divisor
  · have branch : (next.read (firstChoice scratch)).toBool = false :=
      first.trans (decide_eq_false isFirst)
    dsimp only [next, paidSlotOperator, nativeGapAt, selectedStore] at enabled branch ⊢
    simp only [enabled, branch, decide_eq_false isFirst, Bool.false_eq_true, ↓reduceIte]
    apply congrArg (fun rotation =>
      (gapHadamards (oracles := oracles) position qubit
    pair.lower pair.upper pair.ordered).matrix environment *
        rotation)
    exact placedOpenRotation_eq_rotYRight_ports physical environment
      next expansion gap
      numerator divisor (sourceGapPorts position pair) rfl rfl
      (sourceGapDims position qubit pair)

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
