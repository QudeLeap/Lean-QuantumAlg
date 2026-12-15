/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Control
import all QuantumAlg.Components.Classical.ConstantWord.Semantics
import all QuantumAlg.Core.Execution.Classical.Composition.Record
import all QuantumAlg.Core.Execution.Store.Read

/-! # Exact store observation of the paid binary-gap comparison

The loaded divisor, the remainder and the Boolean decision are observations
of the same native sequence and the same returned classical record.
-/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution ClassicalRoutines
noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat} (scratch : GapScratch ctx width)
    (input expected : CInputRef ctx (.unsignedWord (width + 1)))

/-- The two actual instructions that consume the stored power of two. -/
private def compareTail (allowAllocation : Bool) : Circuit model ctx ctx allowAllocation :=
  .seq (BitWord.instruction (execution := model) (gapRemainderOp scratch input) allowAllocation)
    (BitWord.instruction (execution := model) (gapCompareOp scratch expected) allowAllocation)

private def compareTailRecord (allowAllocation : Bool) (store : Store ctx) :
    Store ctx × (compareTail (model := model) scratch input expected allowAllocation).Path :=
  Circuit.sequenceStoreRecord
    (BitWord.instruction (execution := model) (gapRemainderOp scratch input) allowAllocation)
    (BitWord.instruction (execution := model) (gapCompareOp scratch expected) allowAllocation)
    (BitWord.instructionStep (execution := model) (allowAllocation := allowAllocation)
      (gapRemainderOp scratch input))
    (BitWord.instructionStep (execution := model) (allowAllocation := allowAllocation)
      (gapCompareOp scratch expected)) store

/-- Actual native outcomes from the power load, remainder and comparison. -/
def checkRemainderRecord (exponent : Nat) (fits : exponent ≤ width) (store : Store ctx)
    (allowAllocation : Bool := true) :
    Store ctx × (checkRemainder (model := model) scratch input expected exponent fits
      allowAllocation).Path :=
  Circuit.sequenceStoreRecord (ConstantWord.circuit scratch.limit (2 ^ exponent) allowAllocation)
    (compareTail scratch input expected allowAllocation)
    (ConstantWord.foldStep (model := model) (allowAllocation := allowAllocation) scratch.limit
      (List.ofFn (ConstantWord.constantBits (width + 1) (2 ^ exponent))))
    (compareTailRecord scratch input expected allowAllocation) store

/-- The actual comparison keeps every earlier quantum-reference correlation. -/
lemma checkRemainder_execute (exponent : Nat) (fits : exponent ≤ width)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (allowAllocation : Bool := true) :
    (checkRemainder (model := model) scratch input expected exponent fits allowAllocation).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        let result := checkRemainderRecord (model := model) scratch input expected exponent
          fits entry.1 allowAllocation
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  refine Circuit.execute_sequenceStoreRecord
    (ConstantWord.circuit scratch.limit (2 ^ exponent) allowAllocation)
    (compareTail scratch input expected allowAllocation)
    environment _ _ ?_ ?_ Reference state
  · intro Ref Past past current
    exact ConstantWord.constantWord_fold_executeWithPermission (environment := environment)
      scratch.limit
      (List.ofFn (ConstantWord.constantBits (width + 1) (2 ^ exponent))) Ref current allowAllocation
  · intro Ref Past past current
    exact Circuit.execute_sequenceStoreRecord
      (BitWord.instruction (execution := model) (gapRemainderOp scratch input) allowAllocation)
      (BitWord.instruction (execution := model) (gapCompareOp scratch expected) allowAllocation)
      environment _ _
      (fun _ {_} _ prior => BitWord.bitWord_instruction_execute
        (environment := environment) (gapRemainderOp scratch input) prior allowAllocation)
      (fun _ {_} _ prior => BitWord.bitWord_instruction_execute
        (environment := environment) (gapCompareOp scratch expected) prior allowAllocation)
      Ref current

/-- The allocation permission does not change the classical selector's written Store. -/
lemma checkRemainder_sameStore (exponent : Nat) (fits : exponent ≤ width)
    (store : Store ctx) (allowAllocation : Bool) :
    (checkRemainderRecord (model := model) scratch input expected exponent fits store
      allowAllocation).1 =
      (checkRemainderRecord (model := model) scratch input expected exponent fits store).1 := by
  let bits := List.ofFn (ConstantWord.constantBits (width + 1) (2 ^ exponent))
  let applyTail (entry : Store ctx) :=
    (entry.applyOp (gapRemainderOp scratch input)).applyOp (gapCompareOp scratch expected)
  exact congrArg applyTail (ConstantWord.foldStep_sameStore (model := model)
    scratch.limit allowAllocation bits store)

/-- The real remainder and comparison consume the original separate input words. -/
lemma checkRemainder_value (exponent : Nat) (fits : exponent ≤ width) (store : Store ctx)
    (limitFree : scratch.limit.key ∉ input.storageKeys)
    (expectedFree : scratch.limit.key ∉ expected.storageKeys)
    (residueFree : scratch.residue.key ∉ expected.storageKeys) :
    (((checkRemainderRecord (model := model) scratch input expected exponent fits store).1).read
      (gapChoice scratch)).toBool =
      decide ((store.read input).toNat % 2 ^ exponent = (store.read expected).toNat) := by
  let bits := List.ofFn (ConstantWord.constantBits (width + 1) (2 ^ exponent))
  let loaded := (ConstantWord.foldStep (model := model) scratch.limit bits store).1
  let reduced := loaded.applyOp (gapRemainderOp scratch input)
  have capacity : 2 ^ exponent < 2 ^ (width + 1) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
  have divisor : (loaded.read (readWord scratch.limit)).toNat = 2 ^ exponent :=
    (ConstantWord.constantWord_read (model := model) scratch.limit (2 ^ exponent) store).trans
      (Nat.mod_eq_of_lt capacity)
  have numerator : loaded.read input = store.read input :=
    ConstantWord.constantWord_fold_read_other (model := model) scratch.limit bits input
      limitFree store
  have preserved : reduced.read expected = store.read expected :=
    (Store.read_applyOp_of_not_mem_storageKeys loaded (gapRemainderOp scratch input) expected
      (by simpa only [gapRemainderOp, ClassicalOp.outputRef] using residueFree)).trans
      (ConstantWord.constantWord_fold_read_other (model := model) scratch.limit bits expected
        expectedFree store)
  have remWidth : (loaded.read input).toNat % (loaded.read (readWord scratch.limit)).toNat <
      2 ^ (width + 1) :=
    (Nat.mod_le _ _).trans_lt (loaded.read input).toNat_lt
  have remainder : (reduced.read (readWord scratch.residue)).toNat =
      (store.read input).toNat % 2 ^ exponent := by
    have output := congrArg CShape.Value.toNat
      (Store.read_applyOp_output loaded (gapRemainderOp scratch input))
    change (reduced.read (readWord scratch.residue)).toNat =
      (CShape.wordOfNat (width + 1)
        ((loaded.read input).toNat % (loaded.read (readWord scratch.limit)).toNat)).toNat at output
    rw [CShape.wordOfNat_val, CShape.wordModulus, Nat.mod_eq_of_lt remWidth,
      numerator, divisor] at output
    exact output
  change ((reduced.applyOp (gapCompareOp scratch expected)).read
    (gapChoice scratch)).toBool = _
  have output := congrArg CShape.Value.toBool
    (Store.read_applyOp_output reduced (gapCompareOp scratch expected))
  change ((reduced.applyOp (gapCompareOp scratch expected)).read (gapChoice scratch)).toBool =
    decide ((reduced.read (readWord scratch.residue)).toNat = (reduced.read expected).toNat)
      at output
  rw [remainder, preserved] at output
  exact output


/-- The comparison changes only its three named destinations. -/
lemma checkRemainder_preserves {shape : CShape} (exponent : Nat) (fits : exponent ≤ width)
    (store : Store ctx) (other : CInputRef ctx shape)
    (limit : scratch.limit.key ∉ other.storageKeys)
    (residue : scratch.residue.key ∉ other.storageKeys)
    (selected : scratch.selected.key ∉ other.storageKeys) :
    ((checkRemainderRecord (model := model) scratch input expected exponent fits store).1).read
      other = store.read other := by
  let bits := List.ofFn (ConstantWord.constantBits (width + 1) (2 ^ exponent))
  let loaded := (ConstantWord.foldStep (model := model) scratch.limit bits store).1
  let reduced := loaded.applyOp (gapRemainderOp scratch input)
  change (reduced.applyOp (gapCompareOp scratch expected)).read other = _
  refine (Store.read_applyOp_of_not_mem_storageKeys reduced
    (gapCompareOp scratch expected) other selected).trans ?_
  exact (Store.read_applyOp_of_not_mem_storageKeys loaded
      (gapRemainderOp scratch input) other residue).trans
    (ConstantWord.constantWord_fold_read_other (model := model) scratch.limit bits other
      limit store)

variable (upperSet : CInputRef ctx .bit) (lower upper : Fin (width + 1))
    (ordered : lower < upper)

private def activeAnd : ClassicalOp (.product .bit .bit) .bit ctx ctx :=
  .bit .and ctx (.product (gapChoice scratch) upperSet) scratch.selected

/-- The actual recorded last instruction checks the upper endpoint on the comparison Store. -/
def checkGapRecord (store : Store ctx) (allowAllocation : Bool := true) :
    Store ctx × (checkGap (model := model) scratch input expected upperSet
      lower upper ordered allowAllocation).Path :=
  Circuit.sequenceStoreRecord
    (checkRemainder scratch input expected (upper.val - lower.val) (by omega) allowAllocation)
    (BitWord.instruction (execution := model) (activeAnd scratch upperSet) allowAllocation)
    (checkRemainderRecord scratch input expected (upper.val - lower.val) (by omega)
      (allowAllocation := allowAllocation))
    (BitWord.instructionStep (execution := model) (activeAnd scratch upperSet)
      (allowAllocation := allowAllocation)) store

/-- The upper-bit test observes the same complete actual comparison, then records its own result. -/
lemma checkGap_execute (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (allowAllocation : Bool := true) :
    (checkGap (model := model) scratch input expected upperSet lower upper ordered
      allowAllocation).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := checkGapRecord (model := model) scratch input expected upperSet
          lower upper ordered entry.1 allowAllocation
        (result.1, (entry.2.1, (entry.2.2, result.2)))) :=
  Circuit.execute_sequenceStoreRecord
    (checkRemainder scratch input expected (upper.val - lower.val) (by omega) allowAllocation)
    (BitWord.instruction (execution := model) (activeAnd scratch upperSet) allowAllocation)
    environment
    (checkRemainderRecord scratch input expected (upper.val - lower.val) (by omega)
      (allowAllocation := allowAllocation))
    (BitWord.instructionStep (execution := model) (activeAnd scratch upperSet)
      (allowAllocation := allowAllocation))
    (fun ref {_} _ state => checkRemainder_execute scratch input expected
      (upper.val - lower.val) (by omega) environment ref state allowAllocation)
    (fun _ {_} _ prior => BitWord.bitWord_instruction_execute
      (environment := environment) (activeAnd scratch upperSet) prior allowAllocation)
    Reference state

/-- Allocation permission preserves the actual active-gap selector's Store. -/
lemma checkGap_sameStore (store : Store ctx) (allowAllocation : Bool) :
    (checkGapRecord (model := model) scratch input expected upperSet lower upper ordered
      store allowAllocation).1 =
      (checkGapRecord (model := model) scratch input expected upperSet lower upper ordered
        store).1 :=
  congrArg (fun entry => entry.applyOp (activeAnd scratch upperSet))
    (checkRemainder_sameStore (model := model) scratch input expected
      (upper.val - lower.val) (by omega) store allowAllocation)

/-- The real stored enable is true exactly when the lower residue and upper bit both match. -/
lemma checkGap_value (store : Store ctx)
    (limitFree : scratch.limit.key ∉ input.storageKeys)
    (expectedFree : scratch.limit.key ∉ expected.storageKeys)
    (residueFree : scratch.residue.key ∉ expected.storageKeys)
    (upperLimitFree : scratch.limit.key ∉ upperSet.storageKeys)
    (upperResidueFree : scratch.residue.key ∉ upperSet.storageKeys)
    (upperSelectedFree : scratch.selected.key ∉ upperSet.storageKeys) :
    (((checkGapRecord (model := model) scratch input expected upperSet lower upper ordered
      store).1.read (gapChoice scratch))).toBool =
      (decide ((store.read input).toNat % 2 ^ (upper.val - lower.val) =
        (store.read expected).toNat) && (store.read upperSet).toBool) := by
  let before := (checkRemainderRecord (model := model) scratch input expected
    (upper.val - lower.val) (by omega) store).1
  change ((before.applyOp (activeAnd scratch upperSet)).read (gapChoice scratch)).toBool = _
  have selected := checkRemainder_value (model := model) scratch input expected
    (upper.val - lower.val) (by omega) store limitFree expectedFree residueFree
  have upperValue := checkRemainder_preserves (model := model) scratch input expected
    (upper.val - lower.val) (by omega) store upperSet upperLimitFree upperResidueFree
    upperSelectedFree
  change (before.read (gapChoice scratch)).toBool = _ at selected
  change before.read upperSet = _ at upperValue
  have output := congrArg CShape.Value.toBool
    (Store.read_applyOp_output before (activeAnd scratch upperSet))
  have bitAnd (left right : CShape.Value .bit) :
      (Resource.BitOpcode.eval .and (.product left right)).toBool =
        (left.toBool && right.toBool) := by
    cases left
    cases right
    rfl
  change ((before.applyOp (activeAnd scratch upperSet)).read (gapChoice scratch)).toBool =
    (Resource.BitOpcode.eval .and
      (.product (before.read (gapChoice scratch)) (before.read upperSet))).toBool at output
  rw [output, bitAnd, selected, upperValue]

/-- The paid active-slot test preserves every read outside its three actual destinations. -/
lemma checkGap_preserves {shape : CShape} (store : Store ctx) (other : CInputRef ctx shape)
    (limit : scratch.limit.key ∉ other.storageKeys)
    (residue : scratch.residue.key ∉ other.storageKeys)
    (selected : scratch.selected.key ∉ other.storageKeys) :
    (checkGapRecord (model := model) scratch input expected upperSet lower upper ordered
      store).1.read other = store.read other := by
  let before := (checkRemainderRecord (model := model) scratch input expected
    (upper.val - lower.val) (by omega) store).1
  change ((before.applyOp (activeAnd scratch upperSet)).read other) = _
  exact (Store.read_applyOp_of_not_mem_storageKeys before (activeAnd scratch upperSet)
    other selected).trans
    (checkRemainder_preserves (model := model) scratch input expected (upper.val - lower.val)
      (by omega) store other limit residue selected)

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
