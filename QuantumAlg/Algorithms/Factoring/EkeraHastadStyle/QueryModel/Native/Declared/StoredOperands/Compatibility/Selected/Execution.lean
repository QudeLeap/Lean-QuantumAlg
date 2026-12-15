/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Selected.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Normalized.Execution
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.OriginalLabel
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Stage
import all QuantumAlg.Core.Execution.Interpret.Laws

/-! # Original selected unitary and full Store on every actual selected path -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (parameter : CInputRef base (ParameterShape N)) (environment : (model N).Environment)

private abbrev actualWires := Native.nativeOracle_context_wires base noQuantum N

private abbrev actualInput := Native.liftInput base noQuantum N parameter

/-- The original Store-selected operator, with the original physical bank and query member. -/
def compatibleOperator (store : Store (Native.context base noQuantum N)) :
    UnitaryOperator (Native.context base noQuantum N).register :=
  (Native.declaredMember N
    (actualWires base noQuantum N) (store.read (actualInput base noQuantum N parameter))).matrix
      environment.quantum

/-- An actual member keeps every caller Store and applies the original selected unitary. -/
def CompatibleExecution
    (code : Circuit (model N) (Native.context base noQuantum N)
      (Native.context base noQuantum N)) : Prop :=
  ∃ record : Store (Native.context base noQuantum N) →
      Store (Native.context base noQuantum N) × code.Path,
    Circuit.HasStoreUnitaryRecordOn (fun _ => True) code record
      (compatibleOperator base noQuantum N parameter environment) environment ∧
    ∀ store, (record store).1 = store

/-- For every caller Store the true normalized circuit has the original full Reference action. -/
lemma compatibleSelected_storeUnitaryRecord :
    CompatibleExecution base noQuantum N parameter environment
      (compatibleSelected base noQuantum N parameter) := by
  let lifted := actualInput base noQuantum N parameter
  let wires : (layout N).wires = (Native.context base noQuantum N).quantumLayout.wires :=
    (actualWires base noQuantum N).symm.trans
      (Native.context base noQuantum N).quantumLayout_wires.symm
  by_cases legal : 1 < N
  · have codeEq : compatibleSelected base noQuantum N parameter = normalizedStage wires lifted := by
      unfold compatibleSelected
      exact ite_eq_left legal
    rw [codeEq]
    exact normalizedStage_storeUnitaryRecord wires lifted environment ⟨legal⟩
  · let fixed := Native.declaredMember N (actualWires base noQuantum N) (Native.zeroParameter N)
    let physical : Circuit (model N) (Native.context base noQuantum N)
        (Native.context base noQuantum N) := .unitary fixed
    have codeEq : compatibleSelected base noQuantum N parameter = physical := by
      unfold compatibleSelected
      exact ite_eq_right legal
    rw [codeEq]
    let record : Store (Native.context base noQuantum N) →
        Store (Native.context base noQuantum N) × physical.Path := fun store => (store, ())
    have actual : Circuit.HasStoreUnitaryRecordOn (fun _ => True) physical record
        (fun _ => fixed.matrix environment.quantum) environment := by
      intro reference history _ state _
      unfold Circuit.ExecutesStoreUnitaryRecord
      refine (Circuit.execute_unitary environment state fixed).trans ?_
      exact ExecutionState.executionState_mapClassical_congr _ rfl
    refine ⟨record, actual.congr_operator ?_, fun _ => rfl⟩
    intro store _
    exact (congrArg (fun member => UnitaryCircuit.matrix member environment.quantum)
      (Native.declaredMember_eq_zeroParameter (actualWires base noQuantum N)
        (Nat.le_of_not_gt legal) (store.read (actualInput base noQuantum N parameter)))).symm

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
