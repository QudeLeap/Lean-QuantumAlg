/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank
import all QuantumAlg.Components.Classical.ConstantWord.Circuit
import all QuantumAlg.Components.Classical.ConstantWord.Semantics
import all QuantumAlg.Core.Execution.Classical.Composition.Record

/-! # The literal paid constants run on the actual bank and retain their full records -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution ClassicalRoutines

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (bank : Bank ctx width)

local notation "m" => BankModel width oracles
local notation "zeroCode" => ConstantWord.circuit (model := m) (Bank.zero bank) 0 false
local notation "oneCode" => ConstantWord.circuit (model := m) (Bank.one bank) 1 false
local notation "bitCode" => ConstantWord.circuit (model := m) (Bank.oneBit bank) 1 false

private def loadConstantRecord {bits : Nat} (output : CWriteRef ctx (.unsignedWord bits))
    (value : Nat) (store : Store ctx) :
    Store ctx × (ConstantWord.circuit (model := m) output value false).Path :=
  ConstantWord.foldStep (model := m) output
    (List.ofFn (ConstantWord.constantBits bits value)) store false

local notation "zeroRecord" => loadConstantRecord (oracles := oracles) (width := width)
  (Bank.zero bank) 0
local notation "oneRecord" => loadConstantRecord (oracles := oracles) (width := width)
  (Bank.one bank) 1
local notation "bitRecord" => loadConstantRecord (oracles := oracles) (width := width)
  (Bank.oneBit bank) 1

/-- Exact caller writes and all three actual constant-loader path trees. -/
def Bank.constantsRecord (store : Store ctx) :
    Store ctx × (bank.constants (oracles := oracles)).Path :=
  Circuit.sequenceStoreRecord zeroCode (Circuit.seq oneCode bitCode) zeroRecord
    (Circuit.sequenceStoreRecord oneCode bitCode oneRecord bitRecord) store

private lemma loadConstant_execute {bits : Nat} (output : CWriteRef ctx (.unsignedWord bits))
    (value : Nat) (environment : (m).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    (ConstantWord.circuit (model := m) output value false).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := loadConstantRecord (oracles := oracles) (width := width)
          output value entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  unfold ConstantWord.circuit loadConstantRecord
  exact (ConstantWord.constantWord_fold_executeWithPermission (model := m)
    (environment := environment) output
    (List.ofFn (ConstantWord.constantBits bits value)) Reference state false).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)

/-- The actual prerequisite constants preserve every previously present quantum block. -/
lemma Bank.constants_execute (environment : (m).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    bank.constants.execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := bank.constantsRecord (oracles := oracles) entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine Circuit.execute_sequenceStoreRecord zeroCode (Circuit.seq oneCode bitCode)
    environment zeroRecord (Circuit.sequenceStoreRecord oneCode bitCode oneRecord bitRecord)
    (loadConstant_execute bank.zero 0 environment) ?_ Reference state
  intro ref prior finite input
  exact Circuit.execute_sequenceStoreRecord oneCode bitCode environment oneRecord bitRecord
    (loadConstant_execute bank.one 1 environment)
    (loadConstant_execute bank.oneBit 1 environment) ref input

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
