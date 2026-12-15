/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Prefix.GateResources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Prefix.SelectorResources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.InitialX.Original

/-! # The actual selected initial X positions have the original per-order resources -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution
open scoped BigOperators

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}

private lemma prefixRange_count (count : Nat)
    (body : Fin count → Circuit (BankModel width oracles) ctx ctx false)
    (records : ∀ i, Store ctx → Store ctx × (body i).Path)
    (valid : Store ctx → Prop)
    (preserves : ∀ index store, valid store → valid (records index store).1)
    (event : Resource.Event (BankModel width oracles)) (charges : Fin count → Nat)
    (chargesExact : ∀ index store, valid store →
      ResourcePool.count event ((body index).resourcePool (records index store).2) = charges index)
    (store : Store ctx) (holds : valid store) :
    ResourcePool.count event ((Circuit.forRange count body).resourcePool
      (Circuit.forRangeStoreRecord count body records store).2) = ∑ index, charges index := by
  induction count generalizing store with
  | zero => simp [Circuit.forRange, Circuit.resourcePool, Circuit.eventTrace]
  | succ count ih =>
    let rest := Circuit.forRange count (fun index => body index.succ)
    let next := records 0 store
    let tail := Circuit.forRangeStoreRecord count (fun index => body index.succ)
      (fun index => records index.succ) next.1
    change ResourcePool.count event (((body 0).seq rest).resourcePool (next.2, tail.2)) = _
    rw [Fin.sum_univ_succ]
    exact (Circuit.resourcePool_count_seq (body 0) rest event (next.2, tail.2)).trans
      (congrArg₂ Nat.add (chargesExact 0 store holds)
        (ih (fun index => body index.succ) (fun index => records index.succ)
          (fun index => preserves index.succ) (fun index => charges index.succ)
          (fun index => chargesExact index.succ) next.1 (preserves 0 store holds)))

variable (bank : Bank ctx width) (layout : bank.PrefixLayout)
    {N : Nat} (store : Store ctx)
    (values : SlotValues (readWord bank.order) (readWord bank.zero) (readWord bank.one)
      bank.suffix (readWord bank.oneBit) N store)

local notation "m" => BankModel width oracles

include layout values in
private lemma initialXSlot_singleQubit (index : Fin (width + 1)) :
    ResourcePool.count (Resource.Event.gate (model := m) AlgorithmGate.Coordinate.singleQubit)
      ((bank.initialXSlot (oracles := oracles) index).resourcePool
        (initialXSlotRecord (oracles := oracles) bank index store).2) =
      (initialXEnabled N index.val).toNat := by
  let selector := bankPrefixSelector (oracles := oracles) bank index
  let after := bankPrefixRecord (oracles := oracles) bank index store
  let flag := readBit (bank.prefixFlags index).x
  let xgate := prefixGate (oracles := oracles) (width := width + 1) flag
    (bank.position index) (bank.qubit index) Gate.XOp
  let code := Circuit.embed (allowAllocation := false) (ContextEmbedding.identity ctx) xgate
  let xRecord := prefixGateRecord (oracles := oracles) (width := width + 1) flag
    (bank.position index) (bank.qubit index) Gate.XOp after.1
  let event : Resource.Event m := .gate .singleQubit
  have xValue : (after.1.read flag).toBool = initialXEnabled N index.val :=
    (prefixSelector_values (model := m) bank.scratch (bank.prefixFlags index)
      (readWord bank.order) (readWord bank.zero) (bank.suffix index) (readWord bank.oneBit)
      index false store N values.orderValue values.zeroValue (values.suffixValue index)
      values.oneBitValue layout.operands.orderFree layout.operands.zeroFree
      (layout.operands.suffixFree index) layout.operands.oneBitFree layout.operands.firstLowFree
      layout.operands.firstUpperFree (layout.flagLocal index)).1
  have selectorZero := prefixSelector_count (model := m) bank.scratch (readWord bank.order)
    (readWord bank.zero) (bank.suffix index) (readWord bank.oneBit) index (bank.prefixFlags index)
    false event (by
      intro coord
      change (Resource.Event.gate (model := m) .singleQubit) ≠ .classicalOperation coord
      intro impossible
      cases impossible) after.2
  have quantumTrace := prefixGate_record_eventTrace (oracles := oracles) (width := width + 1)
    flag (bank.position index) (bank.qubit index) Gate.XOp after.1
  have cost := Circuit.resourcePool_count_seq selector code event (after.2, xRecord.2)
  change ResourcePool.count event ((selector.seq code).resourcePool (after.2, xRecord.2)) = _
  rw [cost]
  change ResourcePool.count event (selector.resourcePool after.2) +
    ResourcePool.count event (code.resourcePool xRecord.2) = _
  have knownZero : ResourcePool.count event (selector.resourcePool after.2) = 0 := selectorZero
  rw [knownZero, Nat.zero_add]
  change ResourcePool.count event (ResourcePool.ofList (xgate.eventTrace xRecord.2)) = _
  rw [quantumTrace, xValue]
  cases initialXEnabled N index.val <;> simp [event]

include layout values in
/-- Each actual initial X is charged once, exactly on the original carrier's right endpoints. -/
lemma Bank.initialX_singleQubit (positive : 0 < N) (fits : N < 2 ^ (width + 1)) :
    ResourcePool.count (Resource.Event.gate (model := m) AlgorithmGate.Coordinate.singleQubit)
      ((Circuit.forRange (width + 1) (bank.initialXSlot (oracles := oracles))).resourcePool
        (bank.initialXRecord (oracles := oracles) store).2) =
          (OrderExpansion.canonical N positive).gaps := by
  have charged := prefixRange_count (width + 1) (bank.initialXSlot (oracles := oracles))
    (initialXSlotRecord (oracles := oracles) bank)
    (SlotValues (readWord bank.order) (readWord bank.zero) (readWord bank.one) bank.suffix
      (readWord bank.oneBit) N) (initialXSlot_slotValues (oracles := oracles) bank layout)
    (.gate .singleQubit) (fun index => (initialXEnabled N index.val).toNat)
    (fun index current invariant =>
      initialXSlot_singleQubit (oracles := oracles) bank layout current invariant index)
    store values
  refine charged.trans ?_
  have tally (entries : List (Fin (width + 1))) :
      (entries.map (fun index => (initialXEnabled N index.val).toNat)).sum =
        (entries.filter (fun index => initialXEnabled N index.val)).length := by
    induction entries with
    | nil => rfl
    | cons head rest ih =>
      rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases initialXEnabled N head.val <;> simp [Nat.add_comm]
  rw [← List.sum_ofFn]
  have mapped : (List.ofFn (fun index : Fin (width + 1) =>
      (initialXEnabled N index.val).toNat)) =
      (List.ofFn (id : Fin (width + 1) → Fin (width + 1))).map
        (fun index => (initialXEnabled N index.val).toNat) := by
    rw [List.map_ofFn]
    rfl
  rw [mapped, tally, initialX_filter_eq_original positive fits, List.length_ofFn]

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
