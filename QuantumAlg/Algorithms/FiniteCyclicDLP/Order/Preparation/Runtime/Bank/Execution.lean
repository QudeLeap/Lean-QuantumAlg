/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Copy
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Classical
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Parallel

/-! # Compose the actual two-bank node, borrowed copies, and resident outer frame -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

private abbrev BankRecord {ctx : RuntimeCtx .quantum} {width : Nat}
    (oracles : OracleModel) (bank : Bank ctx width) :=
  Store ctx → Store ctx × (bank.circuit (oracles := oracles)).Path

variable {left right caller : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left width} {second : Bank right width}
    (placement : BankPlacement separate first second caller)
    (borrowed : CInputRef caller (.unsignedWord (width + 1)))

private abbrev parallelBanks (services : OracleModel)
    (disjoint : RuntimeCtx.StorageDisjoint left right)
    (lhs : Bank left width) (rhs : Bank right width) :=
  Circuit.parallelQuantum (allowAllocation := false) ClassicalOracleModel.ServiceJoin.emptyJoin
    disjoint (lhs.circuit (oracles := services)) rhs.circuit

private abbrev placedBanks (services : OracleModel) :=
  Circuit.embed (allowAllocation := false) placement.embedding
    (parallelBanks services separate first second)

private def pairedRecord (leftRecord : BankRecord oracles first)
    (rightRecord : BankRecord oracles second) (store : Store caller) :
    Store caller × (placedBanks placement oracles).Path :=
  let pieces := placement.embedding.store store
  let result := Circuit.parallelStoreRecord separate (first.circuit (oracles := oracles))
    second.circuit leftRecord rightRecord pieces.1
  (placement.embedding.store.symm (result.1, pieces.2), result.2)

private def pairedOperator (leftRecord : BankRecord oracles first)
    (leftOperator : Store left → UnitaryOperator left.register)
    (rightOperator : Store right → UnitaryOperator right.register)
    (store : Store caller) : UnitaryOperator caller.register :=
  placement.embedding.liftUnitary
    (Circuit.parallelStoreOperator separate (first.circuit (oracles := oracles)) leftOperator
      rightOperator leftRecord (placement.embedding.store store).1)

/-- The exact placed preparation record contains both copies and both actual child paths. -/
def twoBankPreparationRecord (leftRecord : BankRecord oracles first)
    (rightRecord : BankRecord oracles second) (store : Store caller) :
    Store caller × (twoBankPreparation (oracles := oracles) placement borrowed).Path :=
  Circuit.sequenceStoreRecord (bankCopies (oracles := oracles) placement borrowed)
    (placedBanks placement oracles) (bankCopiesRecord placement borrowed)
    (pairedRecord placement leftRecord rightRecord) store

/-- The complete preparation applies the local child operators to the caller after both copies. -/
def twoBankPreparationOperator (leftRecord : BankRecord oracles first)
    (leftOperator : Store left → UnitaryOperator left.register)
    (rightOperator : Store right → UnitaryOperator right.register)
    (store : Store caller) : UnitaryOperator caller.register :=
  pairedOperator placement leftRecord leftOperator rightOperator
    (bankCopiesRecord (oracles := oracles) placement borrowed store).1

/-- Two exact child records compose with the actual outer copies and existing workspace. -/
lemma twoBankPreparation_executeStoreUnitaryRecord
    (leftRecord : BankRecord oracles first) (rightRecord : BankRecord oracles second)
    (leftOperator : Store left → UnitaryOperator left.register)
    (rightOperator : Store right → UnitaryOperator right.register)
    (environment : (BankModel width oracles).Environment)
    (leftActual : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State left Reference (ClassicalOracleModel.empty.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord first.circuit leftRecord leftOperator
        ⟨environment.quantum,
          ClassicalOracleModel.ServiceJoin.emptyJoin.interpretationLeft environment.classical⟩
          Reference state)
    (rightActual : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State right Reference (ClassicalOracleModel.empty.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord second.circuit rightRecord rightOperator
        ⟨environment.quantum,
          ClassicalOracleModel.ServiceJoin.emptyJoin.interpretationRight environment.classical⟩
          Reference state)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (twoBankPreparation placement borrowed)
      (twoBankPreparationRecord placement borrowed leftRecord rightRecord)
      (twoBankPreparationOperator placement borrowed leftRecord leftOperator rightOperator)
      environment Reference state := by
  let join := ClassicalOracleModel.ServiceJoin.emptyJoin
  let leftCode := first.circuit (oracles := oracles)
  let rightCode := second.circuit (oracles := oracles)
  let bothCode := parallelBanks oracles separate first second
  let scopedCode := placedBanks placement oracles
  let copies := bankCopies (oracles := oracles) placement borrowed
  let copyRecord := bankCopiesRecord (oracles := oracles) placement borrowed
  have bothActual := Circuit.execute_parallelStoreUnitaryRecord_updates (allocation := false)
    join separate leftCode rightCode leftOperator rightOperator environment leftRecord rightRecord
    leftActual rightActual
  have scopedActual (Ref : Register) {H : Type} [Fintype H]
      (input : State caller Ref (ClassicalOracleModel.empty.HiddenState × H)) :
      Circuit.ExecutesStoreUnitaryRecord scopedCode (pairedRecord placement leftRecord rightRecord)
        (pairedOperator placement leftRecord leftOperator rightOperator) environment Ref input := by
    unfold Circuit.ExecutesStoreUnitaryRecord pairedRecord pairedOperator
    have actual := ContextEmbedding.storeUnitary_record_execute
      (model := BankModel width oracles)
      (allocation := false) placement.embedding bothCode
      (Circuit.parallelStoreRecord separate leftCode rightCode leftRecord rightRecord)
      (Circuit.parallelStoreOperator separate leftCode leftOperator rightOperator leftRecord)
      environment bothActual Ref input
    refine actual.trans ?_
    exact @ExecutionState.executionState_mapClassical_congr _ _ _ _ _ _ _ _ _ _ rfl
  have copied := Circuit.HasStoreUnitaryRecordOn.of_classical (fun _ => True) copies copyRecord
    environment (bankCopies_execute placement borrowed environment)
  have actual := Circuit.execute_sequenceStoreUnitaryRecord copies scopedCode copyRecord
    (pairedRecord placement leftRecord rightRecord) (fun _ => 1)
    (pairedOperator placement leftRecord leftOperator rightOperator) environment
    (by
      intro ref prior finite input
      exact copied ref input (fun _ _ => trivial))
    (by
      intro ref prior finite input
      exact scopedActual ref input) Reference state
  unfold Circuit.ExecutesStoreUnitaryRecord twoBankPreparationRecord twoBankPreparationOperator
  simp only [mul_one] at actual
  refine actual.trans ?_
  exact @ExecutionState.executionState_mapClassical_congr _ _ _ _ _ _ _ _ _ _ rfl

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
