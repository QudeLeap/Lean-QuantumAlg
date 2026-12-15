/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Program
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Selection.Support
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Observation
import all QuantumAlg.Components.Classical.ConstantWord.Preservation
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.Trivial.Native.Semantics

/-! # The actual represented order takes the existing certain-zero or nontrivial arm -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (inputs : Inputs geometry G ctx)
    (one : CWriteRef ctx (.unsignedWord (geometry.orderWidth + 1))) (flag : CWriteRef ctx .bit)

local notation "m" => geometry.model G
local notation "orderTest" => orderComparison inputs one flag
local notation "guard" => orderGuard inputs one flag
local notation "literal" => ConstantWord.circuit (model := m) one 1

private def guardDigits : List Bool :=
  List.ofFn (ConstantWord.constantBits (geometry.orderWidth + 1) 1)

private def orderGuardRecord (store : Store ctx) : Store ctx × (guard).Path :=
  Circuit.sequenceStoreRecord literal (BitWord.instruction (execution := m) orderTest)
    (ConstantWord.foldStep (model := m) one (guardDigits (geometry := geometry)))
    (BitWord.instructionStep (execution := m) orderTest) store

private lemma orderGuard_executes (environment : (m).Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference ((m).HiddenState × History)) :
    (guard).execute environment Reference state = state.mapClassical (fun entry =>
      let record := orderGuardRecord inputs one flag entry.1
      (record.1, (entry.2.1, (entry.2.2, record.2)))) := by
  let loaded := ConstantWord.foldStep (model := m) one (guardDigits (geometry := geometry))
  let comparator := BitWord.instruction (execution := m) orderTest
  exact Circuit.execute_sequenceStoreRecord literal comparator environment loaded
    (BitWord.instructionStep (execution := m) orderTest)
    (fun Ref _ _ initial => ConstantWord.constantWord_fold_execute (model := m) one
      (guardDigits (geometry := geometry)) Ref initial)
    (fun _ _ _ initial => BitWord.bitWord_instruction_execute (execution := m) orderTest
      environment initial) Reference state

private lemma orderGuardValue (store : Store ctx) {N : Nat}
    (live : (store.read inputs.order).toNat = N) (apart : one.key ∉ inputs.order.storageKeys) :
    ((orderGuardRecord inputs one flag store).1.read (.storage flag.toCStorageRef)).toBool =
      decide (N = 1) := by
  let bits := guardDigits (geometry := geometry)
  let loaded := (ConstantWord.foldStep (model := m) one bits store).1
  have first := ConstantWord.constantWord_fold_read_other (model := m) one bits inputs.order
    apart store
  have second := ConstantWord.constantWord_read (model := m) one 1 store
  have oneFits : 1 < 2 ^ (geometry.orderWidth + 1) := Nat.one_lt_pow (by omega) (by decide)
  rw [Nat.mod_eq_of_lt oneFits] at second
  have preserved : (loaded.read inputs.order).toNat = N :=
    (congrArg CShape.Value.toNat first).trans live
  have readOne : (loaded.read (ConstantWord.targetRead one)).toNat = 1 := second
  change ((loaded.applyOp (orderTest)).read (.storage flag.toCStorageRef)).toBool = _
  have readback := Store.read_applyOp_output loaded (orderTest)
  change (loaded.applyOp (orderTest)).read (.storage flag.toCStorageRef) =
    .bit (decide ((loaded.read inputs.order).toNat =
      (loaded.read (ConstantWord.targetRead one)).toNat)) at readback
  rw [readback, preserved, readOne]
  rfl

/-- The true charged guard reads the admissible order and records its correct selected arm bit. -/
lemma orderGuard_supported (environment : (m).Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference ((m).HiddenState × History))
    {N : Nat} (live : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read inputs.order).toNat = N) (apart : one.key ∉ inputs.order.storageKeys)
    (output : Store ctx × ((m).HiddenState × (History × (guard).Path)))
    (positive : 0 < (((guard).execute environment Reference state).block output).mass) :
    (output.1.read (.storage flag.toCStorageRef)).toBool = decide (N = 1) := by
  rw [orderGuard_executes] at positive
  obtain ⟨before, recorded, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state _ output).mp positive
  have actual : (orderGuardRecord inputs one flag before.1).1 = output.1 :=
    congrArg Prod.fst recorded
  rw [← actual]
  exact orderGuardValue inputs one flag before.1 (live before supported) apart

/-- For the supplied order-one Store the actual output is certainly the original zero word. -/
lemma orderCase_one_observation (environment : (m).Environment)
    (output : CWriteRef ctx (.option (.unsignedWord geometry.phaseWidth)))
    (nontrivial : Circuit m ctx ctx) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference ((m).HiddenState × History))
    (live : ∀ entry, 0 < (state.block entry).mass → (entry.1.read inputs.order).toNat = 1)
    (apart : one.key ∉ inputs.order.storageKeys) :
    let read (store : Store ctx) := store.read (.storage output.toCStorageRef)
    observeStore ((orderCase inputs one flag output nontrivial).execute
      environment Reference state) read =
      observeStore state (fun _ => .optionSome (CShape.wordOfNat geometry.phaseWidth 0)) := by
  let read (store : Store ctx) := store.read (.storage output.toCStorageRef)
  let zeroWord := CShape.Value.optionSome (CShape.wordOfNat geometry.phaseWidth 0)
  let zeroCode : Circuit m ctx ctx := FiniteCyclicDLP.Trivial.Native.zeroInto output
  let selector : CInputRef ctx .bit := .storage flag.toCStorageRef
  let compare : Circuit m ctx ctx := orderGuard inputs one flag
  let arms : Circuit m ctx ctx := Circuit.ifBit selector zeroCode nontrivial
  let compared := compare.execute environment Reference state
  have actual := fixedBit_execution selector zeroCode nontrivial environment Reference compared
    true (fun entry positive => orderGuard_supported inputs one flag environment Reference
      state live apart entry positive)
  have unwrapped := observeStore_seq compare arms environment Reference state read
  refine unwrapped.trans ((congrArg (fun result => observeStore result read) actual).trans ?_)
  have observed := observeStore_conditional zeroCode nontrivial environment Reference
    true compared read
  refine observed.trans ?_
  have zeroExecution := FiniteCyclicDLP.Trivial.Native.zeroInto_execute (environment := environment)
    output Reference compared
  unfold observeStore
  change (zeroCode.execute environment Reference compared).mapClassical _ = _
  rw [zeroExecution, ExecutionState.executionState_mapClassical_comp_instances
    (result := inferInstance)]
  have returned : compared.mapClassical (fun entry => zeroWord) =
      state.mapClassical (fun entry => zeroWord) := by
    unfold compared compare
    rw [orderGuard_executes, ExecutionState.executionState_mapClassical_comp_instances
      (result := inferInstance)]
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  refine Eq.trans ?_ returned
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  change ((FiniteCyclicDLP.Trivial.Native.zeroIntoStep (environment := environment)
    output (entry.1, entry.2.1)).1.1).read (.storage output.toCStorageRef) = zeroWord
  rw [FiniteCyclicDLP.Trivial.Native.zeroIntoStep_store, Store.read_write_same]

/-- On every admitted nontrivial order the actual paid guard enters the same original body. -/
lemma orderCase_nontrivial_observation (environment : (m).Environment)
    (output : CWriteRef ctx (.option (.unsignedWord geometry.phaseWidth)))
    (nontrivial : Circuit m ctx ctx) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference ((m).HiddenState × History))
    {N : Nat} (notOne : N ≠ 1)
    (live : ∀ entry, 0 < (state.block entry).mass → (entry.1.read inputs.order).toNat = N)
    (apart : one.key ∉ inputs.order.storageKeys) {Label : Type} [Fintype Label]
    (observe : Store ctx → Label) :
    observeStore ((orderCase inputs one flag output nontrivial).execute
      environment Reference state) observe =
      observeStore (nontrivial.execute environment Reference
        ((orderGuard inputs one flag).execute environment Reference state)) observe := by
  let zeroCode : Circuit m ctx ctx := FiniteCyclicDLP.Trivial.Native.zeroInto output
  let selector : CInputRef ctx .bit := .storage flag.toCStorageRef
  let compare : Circuit m ctx ctx := orderGuard inputs one flag
  let arms : Circuit m ctx ctx := Circuit.ifBit selector zeroCode nontrivial
  let compared := compare.execute environment Reference state
  have actual := fixedBit_execution selector zeroCode nontrivial environment Reference compared
    false (fun entry positive => (orderGuard_supported inputs one flag environment Reference
      state live apart entry positive).trans (decide_eq_false notOne))
  have unwrapped := observeStore_seq compare arms environment Reference state observe
  refine unwrapped.trans ((congrArg (fun result => observeStore result observe) actual).trans ?_)
  exact observeStore_conditional zeroCode nontrivial environment Reference false compared
    observe

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
