/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Control.Record
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Scan.Bit

/-! # Actual first-gap and adjacency selectors of a fixed physical slot -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

/-- The two comparisons reuse their word scratch and retain distinct bit outputs. -/
structure SlotScratch {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) where
  gap : GapScratch ctx width
  first : CWriteRef ctx .bit
  upperLow : CWriteRef ctx (.unsignedWord 1)
  upperSet : CWriteRef ctx .bit

section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}
    (scratch : SlotScratch ctx width)

private def firstScratch : GapScratch ctx width :=
  ⟨scratch.gap.limit, scratch.gap.residue, scratch.first⟩

def firstChoice : CInputRef ctx .bit := .storage scratch.first.toCStorageRef

private def upperChoice : CInputRef ctx .bit := .storage scratch.upperSet.toCStorageRef

/-- All six destinations are disjoint from the storage used for this observation. -/
structure SlotScratch.FreshFor {shape : CShape} (input : CInputRef ctx shape) : Prop where
  limit : scratch.gap.limit.key ∉ input.storageKeys
  residue : scratch.gap.residue.key ∉ input.storageKeys
  selected : scratch.gap.selected.key ∉ input.storageKeys
  first : scratch.first.key ∉ input.storageKeys
  upperLow : scratch.upperLow.key ∉ input.storageKeys
  upperSet : scratch.upperSet.key ∉ input.storageKeys

end

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat} (scratch : SlotScratch ctx width)

variable (order zero one : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : Fin (width + 1) → CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CInputRef ctx (.unsignedWord 1))
    (lower upper : Fin (width + 1)) (ordered : lower < upper)

private def selectorTail (allowAllocation : Bool := true) : Circuit model ctx ctx allowAllocation :=
  (suffixBit (model := model) (suffix upper) scratch.upperLow scratch.upperSet oneBit
    allowAllocation).seq
      (checkGap scratch.gap (readWord (suffix lower)) one (upperChoice scratch) lower upper
        ordered allowAllocation)

private def selectorTailRecord (allowAllocation : Bool) (store : Store ctx) :
    Store ctx ×
      (selectorTail (model := model) scratch one suffix oneBit lower upper ordered
        allowAllocation).Path :=
  Circuit.sequenceStoreRecord
    (suffixBit (model := model) (suffix upper) scratch.upperLow scratch.upperSet oneBit
      allowAllocation)
    (checkGap scratch.gap (readWord (suffix lower)) one (upperChoice scratch) lower upper ordered
      allowAllocation)
    (suffixBitRecord (suffix upper) scratch.upperLow scratch.upperSet oneBit
      (allowAllocation := allowAllocation))
    (checkGapRecord scratch.gap (readWord (suffix lower)) one (upperChoice scratch) lower upper
      ordered (allowAllocation := allowAllocation)) store

/-- A fixed slot computes both branch selectors from its actual paid input words. -/
def slotSelector (allowAllocation : Bool := true) : Circuit model ctx ctx allowAllocation :=
  (checkLowest (model := model) (firstScratch scratch) order zero lower allowAllocation).seq
    (selectorTail scratch one suffix oneBit lower upper ordered allowAllocation)

/-- The complete Store and path after all native operations of this selector. -/
def slotSelectorRecord (store : Store ctx) (allowAllocation : Bool := true) :
    Store ctx × (slotSelector (model := model) scratch order zero one suffix oneBit
      lower upper ordered allowAllocation).Path :=
  Circuit.sequenceStoreRecord
    (checkLowest (model := model) (firstScratch scratch) order zero lower allowAllocation)
    (selectorTail scratch one suffix oneBit lower upper ordered allowAllocation)
    (checkRemainderRecord (firstScratch scratch) order zero lower.val (by omega)
      (allowAllocation := allowAllocation))
    (selectorTailRecord scratch one suffix oneBit lower upper ordered allowAllocation) store

/-- The actual selector applies this complete record on arbitrary reference states. -/
lemma slotSelector_execute (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (allowAllocation : Bool := true) :
    (slotSelector (model := model) scratch order zero one suffix oneBit lower upper ordered
      allowAllocation).execute environment Reference state = state.mapClassical (fun entry =>
        let actual := slotSelectorRecord (model := model) scratch order zero one suffix oneBit
          lower upper ordered entry.1 allowAllocation
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine Circuit.execute_sequenceStoreRecord
    (checkLowest (model := model) (firstScratch scratch) order zero lower allowAllocation)
    (selectorTail scratch one suffix oneBit lower upper ordered allowAllocation) environment _ _
    (fun ref {_} _ current => checkRemainder_execute (firstScratch scratch) order zero lower.val
      (by omega) environment ref current allowAllocation)
    ?_ Reference state
  intro Ref History historyFinite prior
  exact Circuit.execute_sequenceStoreRecord
    (suffixBit (model := model) (suffix upper) scratch.upperLow scratch.upperSet oneBit
      allowAllocation)
    (checkGap scratch.gap (readWord (suffix lower)) one (upperChoice scratch) lower upper ordered
      allowAllocation)
    environment _ _
    (fun ref {_} _ current => suffixBit_execute (suffix upper) scratch.upperLow scratch.upperSet
      oneBit environment ref current allowAllocation)
    (fun ref {_} _ current => checkGap_execute scratch.gap (readWord (suffix lower)) one
      (upperChoice scratch) lower upper ordered environment ref current allowAllocation)
    Ref prior

/-- Both permission indices perform the same native operand and flag writes. -/
lemma slotSelector_sameStore (store : Store ctx) (allowAllocation : Bool) :
    (slotSelectorRecord (model := model) scratch order zero one suffix oneBit lower upper ordered
      store allowAllocation).1 =
      (slotSelectorRecord (model := model) scratch order zero one suffix oneBit lower upper
        ordered store).1 := by
  let afterLowest := (checkRemainderRecord (model := model) (firstScratch scratch)
    order zero lower.val (by omega) store allowAllocation).1
  let afterUpper := (suffixBitRecord (model := model) (suffix upper) scratch.upperLow
    scratch.upperSet oneBit afterLowest allowAllocation).1
  change (checkGapRecord (model := model) scratch.gap (readWord (suffix lower))
    one (upperChoice scratch) lower upper ordered afterUpper allowAllocation).1 = _
  rw [checkGap_sameStore]
  have firstEq : afterLowest = (checkRemainderRecord (model := model) (firstScratch scratch)
      order zero lower.val (by omega) store).1 :=
    checkRemainder_sameStore (firstScratch scratch) order zero lower.val (by omega)
      store allowAllocation
  have upperEq : afterUpper = (suffixBitRecord (model := model) (suffix upper) scratch.upperLow
      scratch.upperSet oneBit
      ((checkRemainderRecord (model := model) (firstScratch scratch) order zero lower.val
        (by omega) store).1)).1 := by
    rw [← firstEq]
    rfl
  rw [upperEq]
  rfl

private def afterLowest (lower : Fin (width + 1)) (store : Store ctx) : Store ctx :=
  (checkRemainderRecord (model := model) (firstScratch scratch) order zero lower.val
    (Nat.le_of_lt_succ lower.isLt) store).1

private def afterUpper (lower upper : Fin (width + 1)) (store : Store ctx) : Store ctx :=
  (suffixBitRecord (model := model) (suffix upper) scratch.upperLow scratch.upperSet oneBit
    (afterLowest (model := model) scratch order zero lower store)).1

private lemma afterLowest_read {shape : CShape} (input : CInputRef ctx shape)
    (fresh : scratch.FreshFor input) (store : Store ctx) :
    (afterLowest (model := model) scratch order zero lower store).read input = store.read input :=
  checkRemainder_preserves (model := model) (firstScratch scratch) order zero lower.val
    (Nat.le_of_lt_succ lower.isLt) store input fresh.limit fresh.residue fresh.first

private lemma afterUpper_read {shape : CShape} (input : CInputRef ctx shape)
    (fresh : scratch.FreshFor input) (store : Store ctx) :
    (afterUpper (model := model) scratch order zero suffix oneBit lower upper store).read input =
      store.read input :=
  (suffixBit_preserves (model := model) (suffix upper) scratch.upperLow scratch.upperSet oneBit
    _ input fresh.upperLow fresh.upperSet).trans
    (afterLowest_read (model := model) scratch order zero lower input fresh store)

/-- A later slot still reads the earlier suffixes and constants at their original references. -/
lemma slotSelector_preserves {shape : CShape} (input : CInputRef ctx shape)
    (fresh : scratch.FreshFor input) (store : Store ctx) :
    ((slotSelectorRecord (model := model) scratch order zero one suffix oneBit lower upper ordered
      store).1).read input = store.read input :=
  (checkGap_preserves (model := model) scratch.gap (readWord (suffix lower)) one
    (upperChoice scratch) lower upper ordered _ input fresh.limit fresh.residue
    fresh.selected).trans
    (afterUpper_read (model := model) scratch order zero suffix oneBit lower upper input fresh
      store)

/-- The active selector reads the actual upper bit and tests the actual lower suffix. -/
lemma slotSelector_active (store : Store ctx) (N : Nat)
    (lowValue : (store.read (readWord (suffix lower))).toNat = N >>> lower.val)
    (upperValue : (store.read (readWord (suffix upper))).toNat = N >>> upper.val)
    (oneValue : (store.read one).toNat = 1) (oneBitValue : (store.read oneBit).toNat = 1)
    (lowFree : scratch.FreshFor (readWord (suffix lower)))
    (upperFree : scratch.FreshFor (readWord (suffix upper)))
    (oneFree : scratch.FreshFor one) (oneBitFree : scratch.FreshFor oneBit)
    (upperLimitFree : scratch.gap.limit.key ∉ (upperChoice scratch).storageKeys)
    (upperResidueFree : scratch.gap.residue.key ∉ (upperChoice scratch).storageKeys)
    (upperSelectedFree : scratch.gap.selected.key ∉ (upperChoice scratch).storageKeys) :
    (((slotSelectorRecord (model := model) scratch order zero one suffix oneBit lower upper ordered
      store).1).read (gapChoice scratch.gap)).toBool =
      (decide ((N >>> lower.val) % 2 ^ (upper.val - lower.val) = 1) &&
        N.testBit upper.val) := by
  let input := afterUpper (model := model) scratch order zero suffix oneBit lower upper store
  have upperBit : (input.read (upperChoice scratch)).toBool = N.testBit upper.val :=
    suffixBit_value (model := model) (suffix upper) scratch.upperLow scratch.upperSet oneBit
      (afterLowest (model := model) scratch order zero lower store) upper.val N
      (by rw [afterLowest_read (model := model) scratch order zero lower _ upperFree, upperValue])
      (by rw [afterLowest_read (model := model) scratch order zero lower _ oneBitFree, oneBitValue])
      oneBitFree.upperLow
  change (((checkGapRecord (model := model) scratch.gap (readWord (suffix lower)) one
    (upperChoice scratch) lower upper ordered input).1).read (gapChoice scratch.gap)).toBool = _
  rw [checkGap_value (model := model) scratch.gap (readWord (suffix lower)) one
    (upperChoice scratch) lower upper ordered input lowFree.limit oneFree.limit oneFree.residue
    upperLimitFree upperResidueFree upperSelectedFree, upperBit]
  rw [afterUpper_read (model := model) scratch order zero suffix oneBit lower upper _ lowFree,
    afterUpper_read (model := model) scratch order zero suffix oneBit lower upper _ oneFree,
    lowValue, oneValue]

/-- The first-gap selector is the actual paid zero-prefix comparison on the borrowed order. -/
lemma slotSelector_first (store : Store ctx) (N : Nat)
    (orderValue : (store.read order).toNat = N) (zeroValue : (store.read zero).toNat = 0)
    (orderLimitFree : scratch.gap.limit.key ∉ order.storageKeys)
    (zeroLimitFree : scratch.gap.limit.key ∉ zero.storageKeys)
    (zeroResidueFree : scratch.gap.residue.key ∉ zero.storageKeys)
    (firstLimitFree : scratch.gap.limit.key ∉ (firstChoice scratch).storageKeys)
    (firstResidueFree : scratch.gap.residue.key ∉ (firstChoice scratch).storageKeys)
    (firstSelectedFree : scratch.gap.selected.key ∉ (firstChoice scratch).storageKeys)
    (firstLowFree : scratch.upperLow.key ∉ (firstChoice scratch).storageKeys)
    (firstUpperFree : scratch.upperSet.key ∉ (firstChoice scratch).storageKeys) :
    (((slotSelectorRecord (model := model) scratch order zero one suffix oneBit lower upper ordered
      store).1).read (firstChoice scratch)).toBool = decide (N % 2 ^ lower.val = 0) := by
  change (((checkGapRecord (model := model) scratch.gap (readWord (suffix lower)) one
    (upperChoice scratch) lower upper ordered
      (afterUpper (model := model) scratch order zero suffix oneBit lower upper store)).1).read
      (firstChoice scratch)).toBool = _
  rw [checkGap_preserves (model := model) scratch.gap (readWord (suffix lower)) one
    (upperChoice scratch) lower upper ordered _ _ firstLimitFree firstResidueFree
    firstSelectedFree]
  unfold afterUpper
  rw [suffixBit_preserves (model := model) (suffix upper) scratch.upperLow scratch.upperSet
    oneBit _ _ firstLowFree firstUpperFree]
  change (((checkRemainderRecord (model := model) (firstScratch scratch) order zero lower.val
    (by omega) store).1).read (gapChoice (firstScratch scratch))).toBool = _
  rw [checkRemainder_value (model := model) (firstScratch scratch) order zero lower.val
    (by omega) store orderLimitFree zeroLimitFree zeroResidueFree, orderValue, zeroValue]

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
