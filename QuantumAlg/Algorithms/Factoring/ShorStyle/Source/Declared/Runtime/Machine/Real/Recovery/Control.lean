/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Guard
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Prefix
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Selection
import all QuantumAlg.Components.Classical.ConstantWord.Semantics

/-!
# Actual fixed recovery control and complete Reference record

Stored modulus parity, the real early-factor tag, and the paid order
decision choose fixed children. The genuine rejecting arm clears and packs
the option. Every selected instruction and intermediate record is retained.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

private abbrev literalStep (target : CWriteRef ctx (.unsignedWord (width + 1))) (number : Nat) :=
  ConstantWord.foldStep (model := model) target
    (List.ofFn (ConstantWord.constantBits (width + 1) number))

private lemma literal_execute (target : CWriteRef ctx (.unsignedWord (width + 1))) (number : Nat)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (ConstantWord.circuit (model := model) target number).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := literalStep (model := model) target number entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  ConstantWord.constantWord_fold_execute target _ (environment := environment) Reference state

private abbrev rejectStep (refs : Refs ctx width) :=
  Circuit.sequenceStoreRecord (clearAccepted (model := model) refs) (pack refs)
    (BitWord.instructionStep (execution := model) (clearAcceptedOp refs))
    (BitWord.instructionStep (execution := model) (packResult refs))

private lemma reject_execute (refs : Refs ctx width) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (reject (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := rejectStep (model := model) refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  Circuit.execute_sequenceStoreRecord (clearAccepted (model := model) refs) (pack refs)
    environment (BitWord.instructionStep (execution := model) (clearAcceptedOp refs))
    (BitWord.instructionStep (execution := model) (packResult refs))
    (fun _ _ _ initial => BitWord.bitWord_instruction_execute (clearAcceptedOp refs)
      environment initial)
    (fun _ _ _ initial => BitWord.bitWord_instruction_execute (packResult refs)
      environment initial) Reference state

private abbrev afterOrderCheck (refs : Refs ctx width) : Circuit model ctx ctx :=
  .ifBit (read refs.accepted) (halfOrder refs) (reject refs)

private abbrev afterOrderStep (refs : Refs ctx width) :=
  Circuit.ifBitStoreRecord (read refs.accepted) (halfOrder (model := model) refs) (reject refs)
    (halfOrderStep refs) (rejectStep refs)

private abbrev guardStep (refs : Refs ctx width) :=
  Circuit.sequenceStoreRecord (checkOrder (model := model) refs) (afterOrderCheck refs)
    (orderCheckStep refs) (afterOrderStep refs)

private lemma guard_execute (refs : Refs ctx width) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (guardOrder (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := guardStep (model := model) refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine Circuit.execute_sequenceStoreRecord (checkOrder (model := model) refs)
    (afterOrderCheck refs) environment (orderCheckStep refs) (afterOrderStep refs)
    (orderCheck_execute refs environment) ?_ Reference state
  intro reference history _ input
  exact Circuit.execute_ifBitStoreRecord (read refs.accepted)
    (halfOrder (model := model) refs) (reject refs) environment
    (halfOrderStep refs) (rejectStep refs) (halfOrder_execute refs environment)
    (reject_execute refs environment) reference input

private abbrev recoveredStep (refs : Refs ctx width) :=
  Circuit.sequenceStoreRecord (orderPrefix (model := model) refs) (guardOrder refs)
    (orderPrefixStep refs) (guardStep refs)

private abbrev earlyStep (refs : Refs ctx width) :=
  Circuit.sequenceStoreRecord (BitWord.instruction (execution := model) (loadEarly refs))
    (verifyAndPack refs) (BitWord.instructionStep (execution := model) (loadEarly refs))
    (verifyStep refs)

private abbrev evenStep (refs : Refs ctx width) :=
  Circuit.sequenceStoreRecord (ConstantWord.circuit (model := model) refs.candidate 2)
    (verifyAndPack refs) (literalStep refs.candidate 2) (verifyStep refs)

private abbrev oddStep (refs : Refs ctx width) :=
  Circuit.ifBitStoreRecord (.first (.second refs.parameter)) (early (model := model) refs)
    (recoveredOrder refs) (earlyStep refs) (recoveredStep refs)

private abbrev dispatchStep (refs : Refs ctx width) :=
  Circuit.ifBitStoreRecord (.wordBitGet refs.modulus (Fin.last width))
    (oddBranch (model := model) refs) (even refs) (oddStep refs) (evenStep refs)

private lemma dispatch_execute (refs : Refs ctx width) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (dispatch (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := dispatchStep (model := model) refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine Circuit.execute_ifBitStoreRecord (.wordBitGet refs.modulus (Fin.last width))
    (oddBranch (model := model) refs) (even refs) environment (oddStep refs) (evenStep refs)
    ?_ ?_ Reference state
  · intro reference history _ input
    refine Circuit.execute_ifBitStoreRecord (.first (.second refs.parameter))
      (early (model := model) refs) (recoveredOrder refs) environment (earlyStep refs)
      (recoveredStep refs) ?_ ?_ reference input
    · intro localReference localHistory _ current
      exact Circuit.execute_sequenceStoreRecord
        (BitWord.instruction (execution := model) (loadEarly refs))
        (verifyAndPack refs) environment (BitWord.instructionStep (execution := model)
          (loadEarly refs)) (verifyStep refs) (fun _ _ _ before =>
          BitWord.bitWord_instruction_execute (loadEarly refs) environment before)
        (verify_execute refs environment) localReference current
    · intro localReference localHistory _ current
      exact Circuit.execute_sequenceStoreRecord (orderPrefix (model := model) refs)
        (guardOrder refs) environment (orderPrefixStep refs) (guardStep refs)
        (orderPrefix_execute refs environment) (guard_execute refs environment)
        localReference current
  · intro reference history _ input
    exact Circuit.execute_sequenceStoreRecord (ConstantWord.circuit (model := model)
      refs.candidate 2) (verifyAndPack refs) environment (literalStep refs.candidate 2)
      (verifyStep refs) (literal_execute refs.candidate 2 environment)
      (verify_execute refs environment) reference input

/-- Real initialization and control record the complete paid recovery outcome and path. -/
def step (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (code (model := model) refs).Path :=
  let cleared := BitWord.instructionStep (execution := model) (clearWord refs.zero) store
  let initialized := literalStep (model := model) refs.one 1 cleared.1
  let actual := dispatchStep (model := model) refs initialized.1
  (actual.1, (cleared.2, (initialized.2, actual.2)))

/-- The actual full paid recovery preserves every Reference block and records all genuine writes. -/
lemma code_execute (refs : Refs ctx width) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (code (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := step (model := model) refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  let one := ConstantWord.circuit (model := model) refs.one 1
  let selected := dispatch (model := model) refs
  refine Circuit.execute_sequenceStoreRecord (clear (model := model) refs.zero)
    (.seq one selected) environment (BitWord.instructionStep (execution := model)
      (clearWord refs.zero))
    (Circuit.sequenceStoreRecord one selected (literalStep refs.one 1) (dispatchStep refs))
    (fun _ _ _ input => BitWord.bitWord_instruction_execute (clearWord refs.zero)
      environment input) ?_ Reference state
  intro reference history _ input
  exact Circuit.execute_sequenceStoreRecord one selected environment (literalStep refs.one 1)
    (dispatchStep refs) (literal_execute refs.one 1 environment) (dispatch_execute refs environment)
    reference input

/-- The real comparison operands are initialized before the actual stored-branch dispatch. -/
def initializedStore (refs : Refs ctx width) (store : Store ctx) : Store ctx :=
  (literalStep (model := model) refs.one 1 (store.applyOp (clearWord refs.zero))).1

/-- The real initialized zero and one are independent of every prior scratch value. -/
lemma initialized_constants (refs : Refs ctx width) (store : Store ctx)
    (oneZero : refs.one.key ∉ (read refs.zero).storageKeys) :
    ((initializedStore (model := model) refs store).read (read refs.one)).toNat = 1 ∧
      ((initializedStore (model := model) refs store).read (read refs.zero)).toNat = 0 := by
  let cleared := store.applyOp (clearWord refs.zero)
  have zero : (cleared.read (read refs.zero)).toNat = 0 :=
    (congrArg CShape.Value.toNat (Store.read_applyOp_output store (clearWord refs.zero))).trans
      (FactorRecovery.NativeAdjacentWord.selfXor_toNat (store.read (read refs.zero)))
  have one := ConstantWord.constantWord_read (model := model) refs.one 1 cleared
  have fits : 1 < 2 ^ (width + 1) := by
    have positive := Nat.two_pow_pos width
    rw [pow_succ]
    omega
  refine ⟨one.trans (Nat.mod_eq_of_lt fits), ?_⟩
  exact (congrArg CShape.Value.toNat (ConstantWord.constantWord_fold_read_other
    (model := model) refs.one (List.ofFn (ConstantWord.constantBits (width + 1) 1))
    (read refs.zero) oneZero cleared)).trans zero

/-- Initialization modifies only the two actual constant destinations. -/
lemma initialized_read_other (refs : Refs ctx width) (store : Store ctx)
    {shape : CShape} (observed : CInputRef ctx shape)
    (zeroFree : refs.zero.key ∉ observed.storageKeys)
    (oneFree : refs.one.key ∉ observed.storageKeys) :
    (initializedStore (model := model) refs store).read observed = store.read observed :=
  (ConstantWord.constantWord_fold_read_other (model := model) refs.one
    (List.ofFn (ConstantWord.constantBits (width + 1) 1)) observed oneFree
    (store.applyOp (clearWord refs.zero))).trans
    (Store.read_applyOp_of_not_mem_storageKeys store (clearWord refs.zero) observed zeroFree)

omit [BitWord.Selected model] in
/-- The stored least significant bit is true precisely in the odd modulus branch. -/
private lemma odd_read (value : CShape.Word (width + 1)) (odd : ¬ Even value.toNat) :
    (value.wordBitGet (Fin.last width)).toBool = true := by
  have computed := FactorRecovery.NativeFactorTail.evenOrder_eval value
  rw [decide_eq_false odd] at computed
  cases low : value.wordBitGet (Fin.last width) with
  | bit value =>
    cases value
    · rw [low] at computed
      have impossible : true = false := computed
      cases impossible
    · rfl

/-- The genuine odd branch without an early factor uses the real recovered-order record. -/
lemma code_odd_order_store (refs : Refs ctx width) (store : Store ctx)
    (odd : ¬ Even ((initializedStore (model := model) refs store).read refs.modulus).toNat)
    (noEarly : ((initializedStore (model := model) refs store).read
      refs.parameter).second.first.toBool = false) :
    (step (model := model) refs store).1 =
      (recoveredStep (model := model) refs (initializedStore (model := model) refs store)).1 := by
  let initial := initializedStore (model := model) refs store
  change (Circuit.ifBitStoreRecord (.wordBitGet refs.modulus (Fin.last width))
    (oddBranch (model := model) refs) (even refs) (oddStep refs) (evenStep refs) initial).1 = _
  refine (Circuit.ifBitStoreRecord_store (.wordBitGet refs.modulus (Fin.last width))
    (oddBranch (model := model) refs) (even refs) (oddStep refs) (evenStep refs) initial).trans ?_
  have modulusBit : (initial.read (.wordBitGet refs.modulus (Fin.last width))).toBool = true :=
    odd_read (initial.read refs.modulus) odd
  rw [modulusBit, ite_eq_left rfl]
  change (Circuit.ifBitStoreRecord (.first (.second refs.parameter))
    (early (model := model) refs) (recoveredOrder refs) (earlyStep refs) (recoveredStep refs)
      initial).1 = _
  refine (Circuit.ifBitStoreRecord_store (.first (.second refs.parameter))
    (early (model := model) refs) (recoveredOrder refs) (earlyStep refs) (recoveredStep refs)
      initial).trans ?_
  have earlyBit : (initial.read (.first (.second refs.parameter))).toBool = false := noEarly
  rw [earlyBit, ite_eq_right Bool.false_ne_true]

/-- The real accepted positive-even-order guard enters its actual half-order body. -/
lemma guard_from_positive_even (refs : Refs ctx width) (store : Store ctx)
    (separated : OrderCheckSeparated refs)
    (order : Fin (2 ^ orderWidth width))
    (stored : store.read (read refs.expandedOrder) = .product (.bit true) (.unsignedWord order))
    (positive : 0 < order.val) (evenOrderValue : Even order.val) :
    (guardStep (model := model) refs store).1 =
      (halfOrderStep (model := model) refs (orderCheckStep (model := model) refs store).1).1 := by
  let checked := (orderCheckStep (model := model) refs store).1
  have actual := orderCheck_result (model := model) refs store separated
  rw [stored] at actual
  have accepted : (checked.read (read refs.accepted)).toBool = true := by
    simpa only [CShape.Value.first, CShape.Value.second, CShape.Value.toBool, CShape.Value.toNat,
      decide_eq_true positive, decide_eq_true evenOrderValue, Bool.true_and] using actual
  change (Circuit.ifBitStoreRecord (read refs.accepted) (halfOrder (model := model) refs)
    (reject refs) (halfOrderStep refs) (rejectStep refs) checked).1 = _
  refine (Circuit.ifBitStoreRecord_store (read refs.accepted) (halfOrder (model := model) refs)
    (reject refs) (halfOrderStep refs) (rejectStep refs) checked).trans ?_
  rw [accepted, ite_eq_left rfl]

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery
