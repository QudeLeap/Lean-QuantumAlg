/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank
import all QuantumAlg.Core.Execution.Context.Embedding.References
import all QuantumAlg.Core.Execution.Context.Union.Store.Laws
import all QuantumAlg.Core.Execution.Store.Read

/-! # The two actual bank copies read one borrowed value on the genuine caller Store -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

noncomputable section

open Execution

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {left right caller : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left width} {second : Bank right width}
    (placement : BankPlacement separate first second caller)
    (borrowed : CInputRef caller (.unsignedWord (width + 1)))

local notation "m" => BankModel width oracles
local notation "firstCopy" => loadSuffix borrowed (BankPlacement.leftOrder placement)
local notation "secondCopy" => loadSuffix borrowed (BankPlacement.rightOrder placement)
local notation "copyLeft" => BitWord.instruction (execution := m) firstCopy false
local notation "copyRight" => BitWord.instruction (execution := m) secondCopy false
local notation "firstStep" => fun input =>
  BitWord.instructionStep (execution := m) firstCopy input false
local notation "secondStep" => fun input =>
  BitWord.instructionStep (execution := m) secondCopy input false

/-- The real copy pair's Store and both native output paths. -/
def bankCopiesRecord (store : Store caller) :
    Store caller × (bankCopies (oracles := oracles) placement borrowed).Path :=
  Circuit.sequenceStoreRecord copyLeft copyRight firstStep secondStep store

/-- Both paid copies preserve every external quantum block and the complete old history. -/
lemma bankCopies_execute (environment : (m).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State caller Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    (bankCopies placement borrowed).execute environment Reference state =
      state.mapClassical (fun entry =>
        let next := bankCopiesRecord (oracles := oracles) placement borrowed entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2)))) := by
  exact Circuit.execute_sequenceStoreRecord copyLeft copyRight environment firstStep secondStep
    (fun _ {_} _ input => BitWord.bitWord_instruction_execute firstCopy environment input false)
    (fun _ {_} _ input => BitWord.bitWord_instruction_execute secondCopy environment input false)
    Reference state

/-- The actual caller copy record feeds the same borrowed order to both original bank Stores. -/
lemma bankCopies_both_reads (store : Store caller)
    (leftFresh : placement.leftOrder.key ∉ borrowed.storageKeys)
    (leftNotRight : placement.rightOrder.key ∉ (readWord placement.leftOrder).storageKeys) :
    let after := (bankCopiesRecord (oracles := oracles) placement borrowed store).1
    let localStore := (placement.embedding.store after).1
    let pieces := ContextUnion.split separate localStore
    (pieces.1.read (readWord first.order)).toNat = (store.read borrowed).toNat ∧
      (pieces.2.read (readWord second.order)).toNat = (store.read borrowed).toNat := by
  let middle := store.applyOp firstCopy
  let after := middle.applyOp secondCopy
  let localStore := (placement.embedding.store after).1
  let pieces := ContextUnion.split separate localStore
  have unchanged : middle.read borrowed = store.read borrowed :=
    Store.read_applyOp_of_not_mem_storageKeys store firstCopy borrowed leftFresh
  have leftValue : (after.read (readWord placement.leftOrder)).toNat =
      (store.read borrowed).toNat := by
    rw [Store.read_applyOp_of_not_mem_storageKeys middle secondCopy _ leftNotRight]
    exact loadSuffix_value borrowed placement.leftOrder store
  have rightValue : (after.read (readWord placement.rightOrder)).toNat =
      (store.read borrowed).toNat := by
    exact (loadSuffix_value borrowed placement.rightOrder middle).trans
      (congrArg CShape.Value.toNat unchanged)
  have embedded (input : CInputRef _ (.unsignedWord (width + 1))) :
      localStore.read input = after.read (placement.embedding.input input) := by
    have read := placement.embedding.contextEmbedding_input_read
      localStore (placement.embedding.store after).2 input
    change ((placement.embedding.store).symm (placement.embedding.store after)).read _ = _ at read
    rw [Equiv.symm_apply_apply] at read
    exact read.symm
  have readLeft := ContextUnion.contextUnion_read_join_left separate pieces.1 pieces.2
    (readWord first.order)
  have readRight := ContextUnion.contextUnion_read_join_right separate pieces.1 pieces.2
    (readWord second.order)
  change (ContextUnion.join separate (ContextUnion.split separate localStore).1
    (ContextUnion.split separate localStore).2).read _ = _ at readLeft readRight
  rw [ContextUnion.join_split_store] at readLeft readRight
  change (pieces.1.read (readWord first.order)).toNat = _ ∧
    (pieces.2.read (readWord second.order)).toNat = _
  constructor
  · rw [← readLeft, embedded, placement.leftRead, leftValue]
  · rw [← readRight, embedded, placement.rightRead, rightValue]

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
