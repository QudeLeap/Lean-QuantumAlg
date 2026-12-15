/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.OperationalEquiv
import all QuantumAlg.Core.Execution.Interpret.Laws

/-! # Execute an actual unitary boundary in the original history coordinates -/

namespace QuantumAlg.Circuit.OperationalEquiv

open Execution

noncomputable section

/-- Inserting the native unitary beside the external reference gives the complete original run. -/
private lemma execute_unitary_boundary
    {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum} {allowAllocation : Bool}
    {original first last : Circuit (.quantum gates oracles operations services)
      ctx ctx allowAllocation}
    (unitary : UnitaryCircuit gates oracles ctx.quantumLayout)
    (boundary : OperationalEquiv original
      (first.seq ((Circuit.unitary (operations := operations) (classicalOracles := services)
        (allowAllocation := allowAllocation) unitary).seq last)))
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    let prepared := first.execute environment Reference state
    let rotated := prepared.applyUnitary (fun _ =>
      UnitaryOperator.prodTensor (unitary.matrix environment.quantum)
        (1 : UnitaryOperator Reference))
    let completed := last.execute environment Reference rotated
    completed.mapHistory (fun record => (record.1, (record.2.1.1,
      boundary.path.symm (record.2.1.2, ((), record.2.2))))) =
      original.execute environment Reference state := by
  intro prepared rotated completed
  let native := Circuit.unitary (operations := operations) (classicalOracles := services)
    (allowAllocation := allowAllocation) unitary
  let insertUnit : History × first.Path → (History × first.Path) × Unit :=
    fun record => (record, ())
  have unitAction : native.execute environment Reference prepared =
      State.mapHistory rotated (fun record => (record.1, insertUnit record.2)) := by
    dsimp only [native, rotated, State.mapHistory, insertUnit]
    exact (Circuit.execute_unitary
      (allowAllocation := allowAllocation) environment prepared unitary).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  have suffixHistory : last.execute environment Reference
      (State.mapHistory rotated (fun record => (record.1, insertUnit record.2))) =
        State.mapHistory completed
          (fun record => (record.1, (insertUnit record.2.1, record.2.2))) :=
    Circuit.execute_mapHistory last environment Reference rotated insertUnit
  have suffixAction := (congrArg
    (fun input : State ctx Reference (services.HiddenState × ((History × first.Path) × Unit)) =>
      last.execute environment Reference input) unitAction).trans suffixHistory
  rw [boundary.execute environment Reference state]
  simp only [Circuit.execute_seq]
  rw [suffixAction]
  simp only [insertUnit, State.mapHistory_comp, Function.comp_def]

end

end QuantumAlg.Circuit.OperationalEquiv
