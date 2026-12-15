/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Selector
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Bit
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Classical

/-! # Complete record of one paid native X or H prefix choice -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

noncomputable section

open Execution

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (choice : CInputRef ctx .bit) (wire : Fin ctx.systemCount)
    (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (operator : UnitaryOperator (Qubits 1))

private abbrev PrefixGateModel (width : Nat) (oracles : OracleModel) :=
  ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 width) oracles BitWord.model

local notation "m" => PrefixGateModel width oracles
local notation "native" => Gate.singleQubitAt (RuntimeCtx.quantumLayout ctx)
  oracles operator wire qubit
local notation "whenTrue" => Circuit.unitary (ctx := ctx) (allowAllocation := false)
  (operations := BitWord.model) (classicalOracles := ClassicalOracleModel.empty)
  (AlgorithmGate.Ratio.includeWord (numeratorWidth := 1) (denominatorWidth := width) native)
local notation "whenFalse" => Circuit.id (model := m) (allowAllocation := false) ctx

/-- One literal true/false history is retained on exactly the caller's old Store. -/
def prefixGateRecord (store : Store ctx) :
    Store ctx × (prefixGate (oracles := oracles) (width := width)
      choice wire qubit operator).Path :=
  Circuit.ifBitStoreRecord (model := m) (ctx := ctx) choice whenTrue whenFalse
    (fun next => (next, ())) (fun next => (next, ())) store

/-- The genuine retained flag selects the actual original gate matrix on its physical wire. -/
lemma prefixGate_executeStoreUnitaryRecord (environment : (m).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (prefixGate choice wire qubit operator)
      (prefixGateRecord choice wire qubit operator)
      (fun store => if (store.read choice).toBool then (native).matrix environment.quantum
        else 1) environment Reference state := by
  have runTrue (Ref : Register) {H : Type} [Fintype H]
      (input : State ctx Ref (ClassicalOracleModel.empty.HiddenState × H)) :
      Circuit.ExecutesStoreUnitaryRecord whenTrue (fun next => (next, ()))
        (fun _ => (native).matrix environment.quantum) environment Ref input := by
    unfold Circuit.ExecutesStoreUnitaryRecord
    rw [Circuit.execute_unitary, AlgorithmGate.Ratio.includeWord_matrix]
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  have runFalse (Ref : Register) {H : Type} [Fintype H]
      (input : State ctx Ref (ClassicalOracleModel.empty.HiddenState × H)) :
      Circuit.ExecutesStoreUnitaryRecord whenFalse (fun next => (next, ())) (fun _ => 1)
        environment Ref input :=
    Circuit.HasStoreUnitaryRecordOn.of_classical (fun _ => True) whenFalse
      (fun next => (next, ())) environment
      (fun reference {_} _ current =>
        (Circuit.execute_id_mapClassical (allowAllocation := false) environment
          reference current).trans (ExecutionState.executionState_mapClassical_congr _ rfl))
      Ref input (fun _ _ => trivial)
  exact Circuit.execute_ifBitStoreUnitaryRecord whenTrue whenFalse choice
    (fun next => (next, ())) (fun next => (next, ()))
    (fun _ => (native).matrix environment.quantum) (fun _ => 1)
    environment runTrue runFalse Reference state

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
