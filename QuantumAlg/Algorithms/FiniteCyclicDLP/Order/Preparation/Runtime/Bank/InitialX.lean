/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.GateRecord
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Selector.Record
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Classical
import all QuantumAlg.Core.Execution.Composition.Identity

/-! # Exact chronological caller record of the initial X word and paid prefix flags -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

noncomputable section

open Execution

section Range

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}

private def rangeOperator : (count : Nat) →
    (body : Fin count → Circuit (BankModel width oracles) ctx ctx false) →
    ((index : Fin count) → Store ctx → Store ctx × (body index).Path) →
    (Fin count → Store ctx → UnitaryOperator ctx.register) →
    Store ctx → UnitaryOperator ctx.register
  | 0, _, _, _, _ => 1
  | count + 1, body, steps, operators, store =>
      rangeOperator count (fun index => body index.succ) (fun index => steps index.succ)
        (fun index => operators index.succ) (steps 0 store).1 * operators 0 store

private lemma execute_rangeStoreUnitaryRecord (count : Nat)
    (body : Fin count → Circuit (BankModel width oracles) ctx ctx false)
    (records : (index : Fin count) → Store ctx → Store ctx × (body index).Path)
    (operators : Fin count → Store ctx → UnitaryOperator ctx.register)
    (environment : (BankModel width oracles).Environment)
    (actual : ∀ (index : Fin count) (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord (body index) (records index) (operators index)
        environment Reference state) :
    ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord (Circuit.forRange count body)
        (Circuit.forRangeStoreRecord count body records)
        (rangeOperator count body records operators) environment Reference state := by
  induction count with
  | zero =>
    intro Reference History finite state
    exact Circuit.HasStoreUnitaryRecordOn.of_classical (fun _ => True)
      (Circuit.id (model := BankModel width oracles) (allowAllocation := false) ctx)
      (fun store => (store, ())) environment
      (fun ref {_} _ input => (Circuit.execute_id_mapClassical (allowAllocation := false)
        environment ref input).trans (ExecutionState.executionState_mapClassical_congr _ rfl))
      Reference state (fun _ _ => trivial)
  | succ count ih =>
    intro Reference History finite state
    let remaining := fun index : Fin count => body index.succ
    let steps := fun index : Fin count => records index.succ
    let gates := fun index : Fin count => operators index.succ
    exact Circuit.execute_sequenceStoreUnitaryRecord (body 0) (Circuit.forRange count remaining)
      (records 0) (Circuit.forRangeStoreRecord count remaining steps)
      (operators 0) (rangeOperator count remaining steps gates) environment (actual 0)
      (ih remaining steps gates (fun index => actual index.succ)) Reference state

end Range

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel} (bank : Bank ctx width)
    (index : Fin (width + 1))

local notation "m" => BankModel width oracles
local notation "flags" => Bank.prefixFlags bank index
local notation "target" => Bank.position bank index
local notation "qubit" => Bank.qubit bank index
local notation "xInput" => CInputRef.storage (CWriteRef.toCStorageRef (PrefixFlags.x flags))
private def bankPrefixSelector : Circuit m ctx ctx false :=
  prefixSelector (model := m) bank.scratch (readWord bank.order) (readWord bank.zero)
    (bank.suffix index) (readWord bank.oneBit) index flags false

private def bankPrefixRecord (store : Store ctx) :
    Store ctx × (bankPrefixSelector (oracles := oracles) bank index).Path :=
  prefixSelectorRecord (model := m) bank.scratch (readWord bank.order) (readWord bank.zero)
    (bank.suffix index) (readWord bank.oneBit) index flags false store

local notation "paid" => bankPrefixSelector (oracles := oracles) bank index
local notation "paidRecord" => bankPrefixRecord (oracles := oracles) bank index
local notation "gate" => prefixGate (oracles := oracles) (width := width + 1)
  xInput target qubit Gate.XOp
local notation "embedded" => Circuit.embed (allowAllocation := false)
  (ContextEmbedding.identity ctx) gate
local notation "gateRecord" => prefixGateRecord (oracles := oracles) (width := width + 1)
  xInput target qubit Gate.XOp

private def initialXSlotRecord (store : Store ctx) :
    Store ctx × (bank.initialXSlot (oracles := oracles) index).Path :=
  Circuit.sequenceStoreRecord paid embedded paidRecord gateRecord store

private def initialXSlotOperator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  let next := (paidRecord store).1
  if (next.read xInput).toBool then
    (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp target qubit).matrix environment
  else 1

private lemma initialXSlot_execute (environment : (m).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (bank.initialXSlot index)
      (initialXSlotRecord bank index) (initialXSlotOperator bank index environment.quantum)
      environment Reference state := by
  let quantumOperator (store : Store ctx) :=
    if (store.read xInput).toBool then
      (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp target qubit).matrix
        environment.quantum
    else 1
  have selectors := Circuit.HasStoreUnitaryRecordOn.of_classical (fun _ => True) paid paidRecord
    environment (prefixSelector_execute bank.scratch (readWord bank.order) (readWord bank.zero)
      (bank.suffix index) (readWord bank.oneBit) index flags false environment)
  have actual := Circuit.execute_sequenceStoreUnitaryRecord paid embedded paidRecord gateRecord
    (fun _ => 1) quantumOperator environment
    (by intro ref prior finite input; exact selectors ref input (fun _ _ => trivial))
    (by
      intro ref prior finite input
      exact (Circuit.execute_identity_embed gate environment ref input).trans
        (prefixGate_executeStoreUnitaryRecord xInput target qubit Gate.XOp environment ref input))
    Reference state
  unfold Circuit.ExecutesStoreUnitaryRecord initialXSlotRecord initialXSlotOperator
  simp only [mul_one] at actual
  refine actual.trans ?_
  exact @ExecutionState.executionState_mapClassical_congr _ _ _ _ _ _ _ _ _ _ rfl

/-- Every original initial X or inactive slot has its real chronological recorded path. -/
def Bank.initialXRecord (store : Store ctx) :
    Store ctx × (Circuit.forRange (width + 1) (bank.initialXSlot (oracles := oracles))).Path :=
  Circuit.forRangeStoreRecord (width + 1) bank.initialXSlot
    (initialXSlotRecord (oracles := oracles) bank) store

/-- Composition of the actual X word on the actual prefix selector Stores. -/
def Bank.initialXOperator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  rangeOperator (width + 1) bank.initialXSlot (initialXSlotRecord (oracles := oracles) bank)
    (fun index => initialXSlotOperator bank index environment) store

/-- The original initial word retains the paid H flags for the next physical layer. -/
lemma Bank.initialX_executeStoreUnitaryRecord (environment : (m).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (Circuit.forRange (width + 1) bank.initialXSlot)
      bank.initialXRecord (bank.initialXOperator environment.quantum)
      environment Reference state :=
  execute_rangeStoreUnitaryRecord (width + 1) bank.initialXSlot
    (initialXSlotRecord bank) (fun slot => initialXSlotOperator bank slot environment.quantum)
    environment (fun slot => initialXSlot_execute bank slot environment) Reference state

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
