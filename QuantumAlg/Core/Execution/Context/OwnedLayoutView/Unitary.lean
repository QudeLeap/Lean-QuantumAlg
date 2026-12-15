/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.OwnedLayoutView
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.Context.OwnedLayoutView
import all QuantumAlg.Core.Execution.State.Coordinate.Unitary

/-! # Transport a complete Store-dependent native record through the actual owned layout view -/

namespace QuantumAlg.OwnedLayoutView

noncomputable section

open Execution

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {original viewed : RuntimeCtx .quantum} (view : OwnedLayoutView original viewed)

/-- Regroup the same physical operator back onto its original ordered wire list. -/
def liftUnitary (operator : UnitaryOperator viewed.register) : UnitaryOperator original.register :=
  UnitaryOperator.reindex (Equiv.cast (congrArg Register.Index view.register_eq)).symm operator

private lemma join_unitary_record {Reference : Register} {H K : Type}
    [Fintype H] [Fintype K]
    (state : State original Reference H)
    (action : Store viewed → UnitaryOperator viewed.register)
    (record : Store viewed × H → Store viewed × K) :
    view.join (((view.split state).applyUnitary fun entry =>
      UnitaryOperator.prodTensor (action entry.1) (1 : UnitaryOperator Reference)).mapClassical
        record) =
      (state.applyUnitary (fun entry => UnitaryOperator.prodTensor
        (view.liftUnitary (action (view.store entry.1)))
        (1 : UnitaryOperator Reference))).mapClassical
          ((view.record K).symm ∘ record ∘ view.record H) := by
  let basis := view.referenceBasis Reference
  let labels := view.record H
  let old := (state.mapClassical labels).reindex basis
  let applyGate (entry : Store viewed × H) :=
    UnitaryOperator.prodTensor (action entry.1) (1 : UnitaryOperator Reference)
  let restored := (view.record K).symm
  change (((old.applyUnitary applyGate).mapClassical record).mapClassical restored).reindex
    basis.symm = _
  rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
  have transport := ExecutionState.coordinate_storeUnitary_mapClassical state labels basis
    applyGate (restored ∘ record)
  refine transport.trans ?_
  simp only [applyGate]
  exact @ExecutionState.executionState_mapClassical_congr _ _ _ _ _ _ _ _ _ _ rfl

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {allowAllocation : Bool}
    (body : Circuit (.quantum gates oracles operations services) viewed viewed false)
    (record : Store viewed → Store viewed × body.Path)
    (operator : Store viewed → UnitaryOperator viewed.register)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)

/-- The real owned grouping preserves the actual local record, native action, and old Reference. -/
lemma storeUnitary_record_execute
    (child : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State viewed Reference (services.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord body record operator environment Reference state)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State original Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (Circuit.ownedLayoutView (allowAllocation := allowAllocation)
      view body) (fun store =>
        let next := record (view.store store)
        (view.store.symm next.1, next.2))
      (fun store => view.liftUnitary (operator (view.store store)))
      environment Reference state := by
  have run := Circuit.execute_ownedLayoutView (allowAllocation := allowAllocation)
    view body environment Reference state
  have localRun := child Reference (view.split state)
  unfold Circuit.ExecutesStoreUnitaryRecord at localRun ⊢
  refine run.trans ?_
  refine (congrArg (fun localState : State viewed Reference
    (services.HiddenState × (History × body.Path)) => view.join localState) localRun).trans ?_
  have joined := join_unitary_record view state operator (fun entry =>
    let next := record entry.1
    (next.1, (entry.2.1, (entry.2.2, next.2))))
  refine (congrArg (fun localState : State viewed Reference
    (services.HiddenState × (History × body.Path)) => view.join localState) ?_).trans
      (joined.trans ?_)
  · exact @ExecutionState.executionState_mapClassical_congr _ _ _ _ _ _ _ _ _ _ rfl
  · exact @ExecutionState.executionState_mapClassical_congr _ _ _ _ _ _ _ _ _ _ rfl

end

end QuantumAlg.OwnedLayoutView
