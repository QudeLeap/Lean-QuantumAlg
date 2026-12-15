/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Service
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Record
import all QuantumAlg.Core.Execution.Context.OwnedLayoutView.Unitary

/-! # The placed bank record runs under the original group service and original wire order -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution OrderPreparation.Runtime

noncomputable section

variable {outer viewed left right : RuntimeCtx .quantum}
    {width : Nat} {oracles : OracleModel} {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left width} {second : Bank right width}
    (view : OwnedLayoutView outer viewed) (placement : BankPlacement separate first second viewed)
    (borrowed : CInputRef viewed (.unsignedWord (width + 1))) (services : ClassicalOracleModel)

private abbrev PairModel (width : Nat) (oracles : OracleModel)
    (services : ClassicalOracleModel) :=
  ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 (width + 1)) oracles BitWord.model services

local notation "child" => twoBankPreparation (oracles := oracles) placement borrowed
local notation "childRecord" => twoBankPreparationRecord (oracles := oracles) placement borrowed
  first.record second.record
local notation "childOperator" => fun interpretation =>
  twoBankPreparationOperator (oracles := oracles) placement borrowed first.record
    (first.operator interpretation) (second.operator interpretation)
local notation "framed" => keepService (allowAllocation := false) services child
local notation "framedRecord" => keepServiceRecord services child childRecord
local notation "framedOperator" => fun interpretation =>
  keepServiceOperator child childRecord (childOperator interpretation)

private def pairCode : Circuit (PairModel width oracles services) outer outer :=
  .ownedLayoutView view framed

private def pairRecord (store : Store outer) :
    Store outer × (pairCode (oracles := oracles) view placement borrowed services).Path :=
  let next := framedRecord (view.store store)
  (view.store.symm next.1, next.2)

private def pairOperator (interpretation : oracles.Interpretation) (store : Store outer) :
    UnitaryOperator outer.register :=
  view.liftUnitary (framedOperator interpretation (view.store store))

/-- Retain the same placed record, service state, and arbitrary reference through the owned view. -/
lemma preparePair_executeRecord (environment : (PairModel width oracles services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (pairCode (oracles := oracles) view placement borrowed services)
      (pairRecord (oracles := oracles) view placement borrowed services)
      (pairOperator view placement borrowed environment.quantum) environment
      Reference state := by
  apply view.storeUnitary_record_execute framed framedRecord
    (framedOperator environment.quantum) environment _ Reference state
  intro Reference History finite localState
  exact keepService_actual services child childRecord (childOperator environment.quantum)
    environment (twoBankPreparation_actual placement borrowed ⟨environment.quantum, ()⟩)
    Reference localState

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
