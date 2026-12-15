/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.GateRecord
import all QuantumAlg.Core.Execution.Time

/-! # The real fixed single-qubit prefix arm charges precisely its paid flag -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (choice : CInputRef ctx .bit) (target : Fin ctx.systemCount)
    (qubit : (ctx.quantumLayout.wire target).dimension = 2)
    (operator : UnitaryOperator (Qubits 1)) (store : Store ctx)

local notation "code" => prefixGate (oracles := oracles) (width := width) choice target qubit
  operator
local notation "record" => prefixGateRecord (oracles := oracles) (width := width) choice target
  qubit operator store

private abbrev Model (width : Nat) (oracles : OracleModel) :=
  ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 width) oracles BitWord.model

private lemma prefixGate_record_path :
    (record).2 = if (store.read choice).toBool then (Sum.inl () : Unit ⊕ Unit) else
      Sum.inr () := by
  cases selected : (store.read choice).toBool
  · simp [prefixGateRecord, Circuit.ifBitStoreRecord, selected]
    rfl
  · simp [prefixGateRecord, Circuit.ifBitStoreRecord, selected]
    rfl

/-- Every quantum count is computed from the same complete recorded selected branch. -/
lemma prefixGate_record_eventTrace :
    (code).eventTrace (record).2 =
      if (store.read choice).toBool then
        [Resource.Event.gate (model := Model width oracles) AlgorithmGate.Coordinate.singleQubit]
      else [] := by
  rw [prefixGate_record_path]
  cases (store.read choice).toBool <;> rfl

/-- A selected native prefix gate uses one quantum layer and an idle branch uses zero. -/
lemma prefixGate_record_quantumTime :
    (code).quantumTime (record).2 = (store.read choice).toBool.toNat := by
  rw [prefixGate_record_path]
  cases (store.read choice).toBool <;> rfl

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
