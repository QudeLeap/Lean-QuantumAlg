/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Control
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Preservation

/-!
# Caller reads through the actual paid recovery arms

The modulus, the earlier selector, and all other caller reads disjoint from
the actual writes can pass into this scope and survive every selected path.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat} {shape : CShape}

private def writtenKeys (refs : Refs ctx width) : List StorageKey :=
  [refs.base.key, refs.order.key, refs.expandedOrder.key, refs.zeroOrder.key,
    refs.halfOrder.key, refs.halfPower.key, refs.adjacent.key, refs.candidate.key,
    refs.zero.key, refs.one.key, refs.accepted.key, refs.upper.key, refs.division.key,
    refs.resultWord.key, refs.output.key]

omit [BitWord.Selected model] in
private lemma ifBit_read (test : CInputRef ctx .bit)
    (yes no : Circuit model ctx ctx) (yesStep : Store ctx → Store ctx × yes.Path)
    (noStep : Store ctx → Store ctx × no.Path) (store : Store ctx)
    (other : CInputRef ctx shape)
    (yesReads : (yesStep store).1.read other = store.read other)
    (noReads : (noStep store).1.read other = store.read other) :
    (Circuit.ifBitStoreRecord test yes no yesStep noStep store).1.read other =
      store.read other := by
  rw [Circuit.ifBitStoreRecord_store]
  split
  · exact yesReads
  · exact noReads

/-- Stored-input order recovery modifies only its three active destinations. -/
lemma prefix_read_other (refs : Refs ctx width) (before : Store ctx)
    (other : CInputRef ctx shape) (baseFree : refs.base.key ∉ other.storageKeys)
    (orderFree : refs.order.key ∉ other.storageKeys)
    (expandedFree : refs.expandedOrder.key ∉ other.storageKeys) :
    (orderPrefixStep (model := model) refs before).1.read other = before.read other := by
  let loaded := before.applyOp (packBase refs)
  let decoded := (decoderStep (model := model) refs loaded).1
  exact (Store.read_applyOp_of_not_mem_storageKeys decoded (unpackOrder refs) other
    expandedFree).trans
    ((OrderRecovery.Native.Runtime.nativeRecovery_into_read_other (model := model)
      refs.modulus (read refs.base) refs.phase refs.order other orderFree loaded).trans
      (Store.read_applyOp_of_not_mem_storageKeys before (packBase refs) other baseFree))

/-- Every actual recovery path preserves complete caller reads outside its output and scratch. -/
lemma step_read_other (refs : Refs ctx width) (store : Store ctx)
    (other : CInputRef ctx shape) (free : ∀ key ∈ writtenKeys refs, key ∉ other.storageKeys) :
    (step (model := model) refs store).1.read other = store.read other := by
  have fBase := free refs.base.key (by simp [writtenKeys])
  have fOrder := free refs.order.key (by simp [writtenKeys])
  have fExpanded := free refs.expandedOrder.key (by simp [writtenKeys])
  have fZeroOrder := free refs.zeroOrder.key (by simp [writtenKeys])
  have fHalf := free refs.halfOrder.key (by simp [writtenKeys])
  have fPower := free refs.halfPower.key (by simp [writtenKeys])
  have fAdjacent := free refs.adjacent.key (by simp [writtenKeys])
  have fCandidate := free refs.candidate.key (by simp [writtenKeys])
  have fZero := free refs.zero.key (by simp [writtenKeys])
  have fOne := free refs.one.key (by simp [writtenKeys])
  have fAccepted := free refs.accepted.key (by simp [writtenKeys])
  have fUpper := free refs.upper.key (by simp [writtenKeys])
  have fDivision := free refs.division.key (by simp [writtenKeys])
  have fWord := free refs.resultWord.key (by simp [writtenKeys])
  have fOutput := free refs.output.key (by simp [writtenKeys])
  have packRead (before : Store ctx) : (packStep (model := model) refs before).1.read other =
      before.read other :=
    (Store.read_applyOp_of_not_mem_storageKeys (before.applyOp (resizeResult refs))
      (packResult refs) other fOutput).trans
      (Store.read_applyOp_of_not_mem_storageKeys before (resizeResult refs) other fWord)
  have checkRead (before : Store ctx) :
      (PaidVerification.step (model := model) (verification refs) before).1.read other =
        before.read other :=
    PaidVerification.preserves (model := model) (verification refs) before other
      fAccepted fUpper fDivision
  have verifyRead (before : Store ctx) : (verifyStep (model := model) refs before).1.read other =
      before.read other :=
    (packRead (PaidVerification.step (model := model) (verification refs) before).1).trans
      (checkRead before)
  have rejectRead (before : Store ctx) : (rejectStep (model := model) refs before).1.read
      other = before.read other :=
    (Store.read_applyOp_of_not_mem_storageKeys (before.applyOp (clearAcceptedOp refs))
      (packResult refs) other fOutput).trans
      (Store.read_applyOp_of_not_mem_storageKeys before (clearAcceptedOp refs) other fAccepted)
  have selectRead (before : Store ctx) : (selectStep (model := model) refs before).1.read
      other = before.read other := by
    let left := (adjacentGCDStep (model := model) refs false before).1
    let verified := (PaidVerification.step (model := model) (verification refs) left).1
    change (afterCheckStep (model := model) refs verified).1.read other = _
    refine (ifBit_read (read refs.accepted) (packVerified refs) (rightCandidate refs)
      (packStep refs) (rightStep refs) verified other (packRead verified) ?_).trans
      ((checkRead left).trans
        (adjacentGCD_read_other (model := model) refs false before other fAdjacent fCandidate))
    exact (verifyRead (adjacentGCDStep (model := model) refs true verified).1).trans
      (adjacentGCD_read_other (model := model) refs true verified other fAdjacent fCandidate)
  have guardRead (before : Store ctx) : (guardStep (model := model) refs before).1.read
      other = before.read other := by
    let checked := (orderCheckStep (model := model) refs before).1
    change (afterOrderStep (model := model) refs checked).1.read other = _
    refine (ifBit_read (read refs.accepted) (halfOrder refs) (reject refs)
      (halfOrderStep refs) (rejectStep refs) checked other ?_ (rejectRead checked)).trans
      (orderCheck_read_other (model := model) refs before other fZeroOrder fAccepted fUpper)
    exact (selectRead (powerPrefixStep (model := model) refs checked).1).trans
      (powerPrefix_read_other (model := model) refs checked other fHalf fPower)
  let initial := initializedStore (model := model) refs store
  have oddRead : (oddStep (model := model) refs initial).1.read other = initial.read other := by
    refine ifBit_read (.first (.second refs.parameter)) (early refs) (recoveredOrder refs)
      (earlyStep refs) (recoveredStep refs) initial other ?_ ?_
    · exact (verifyRead (initial.applyOp (loadEarly refs))).trans
        (Store.read_applyOp_of_not_mem_storageKeys initial (loadEarly refs) other fCandidate)
    · exact (guardRead (orderPrefixStep (model := model) refs initial).1).trans
        (prefix_read_other (model := model) refs initial other fBase fOrder fExpanded)
  have evenRead : (evenStep (model := model) refs initial).1.read other = initial.read other :=
    (verifyRead (literalStep (model := model) refs.candidate 2 initial).1).trans
      (ConstantWord.constantWord_fold_read_other (model := model) refs.candidate
        (List.ofFn (ConstantWord.constantBits (width + 1) 2)) other fCandidate initial)
  change (dispatchStep (model := model) refs initial).1.read other = _
  exact (ifBit_read (.wordBitGet refs.modulus (Fin.last width)) (oddBranch refs) (even refs)
    (oddStep refs) (evenStep refs) initial other oddRead evenRead).trans
    (initialized_read_other (model := model) refs store other fZero fOne)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery
