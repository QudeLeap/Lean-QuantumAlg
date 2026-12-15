/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Group.Semantics
import all QuantumAlg.Core.Algorithm.ExecutionState.Map.Support
import all QuantumAlg.Core.Execution.State.History.Selection
import all QuantumAlg.Core.Execution.Circuit.History.Selection

/-! # Deterministic group dispatch retains the complete recorded transition -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalFiniteGroupOracle

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

variable {G : Type u} [Group G] [Fintype G] {gates : GateModel} {oracles : OracleModel}
    {ctx : RuntimeCtx .quantum} (operand : CInputRef ctx (.finite (cardinality G)))
    (operation : Fin (cardinality G) → Query (cardinality G)) (result : CWriteRef ctx .bit)

local notation "m" => groupExec (G := G) (gates := gates) (oracles := oracles)
local notation "code" => groupOperand (gates := gates) (oracles := oracles) operand operation result
local notation "paths" => operandPath (gates := gates) (oracles := oracles) operand operation result

private abbrev Label := Fin (cardinality G)

private def returnedOperand (label : Label (G := G)) (entry : Store ctx × (m).HiddenState) :
    (Store ctx × (m).HiddenState) × (code).Path :=
  let next := groupQueryRecord (gates := gates) (oracles := oracles) (operation label) result entry
  (next.1, (paths).symm ⟨label, next.2⟩)

/-- The actual selected arm and original service transition on each Store. -/
def groupOperandRecord (entry : Store ctx × (m).HiddenState) :
    (Store ctx × (m).HiddenState) × (code).Path :=
  returnedOperand (gates := gates) (oracles := oracles) operand operation result
    (entry.1.read operand).toFin entry

private def groupRecordLabels {History : Type} (label : Label (G := G))
    (entry : Store ctx × ((m).HiddenState × History)) :
    Store ctx × ((m).HiddenState × (History × (code).Path)) :=
  let next := returnedOperand (gates := gates) (oracles := oracles) operand operation result label
    (entry.1, entry.2.1)
  (next.1.1, (next.1.2, (entry.2.2, next.2)))

private lemma groupOperand_exact_label (quantum : oracles.Interpretation) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference ((m).HiddenState × History))
    (label : Label (G := G))
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read operand).toFin = label) :
    (code).execute (oracleEnvironment (G := G) (gates := gates) quantum) Reference state =
      state.mapClassical (groupRecordLabels (gates := gates) (oracles := oracles)
        operand operation result label) := by
  let environment := oracleEnvironment (G := G) (gates := gates) quantum
  let actual := (code).execute environment Reference state
  let blur (entry : Store ctx × ((m).HiddenState × (History × (code).Path))) :=
    (entry.1, (entry.2.1, (entry.2.2.1, (paths) entry.2.2.2)))
  let restore (entry : Store ctx × ((m).HiddenState × (History ×
      ((label : Fin (cardinality G)) ×
        (groupArm (gates := gates) (oracles := oracles) operation result label).Path)))) :
      Store ctx × ((m).HiddenState × (History × (code).Path)) :=
    (entry.1, (entry.2.1, (entry.2.2.1, (paths).symm entry.2.2.2)))
  have decoded := groupOperand_decoded_record (gates := gates) operand operation result
    quantum Reference label state fixed
  have recoded := congrArg (fun next => next.mapClassical restore) decoded
  rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance),
    ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)] at recoded
  have identity : restore ∘ blur = id := by
    funext entry
    rcases entry with ⟨store, hidden, history, nativePath⟩
    change (store, (hidden, (history, (paths).symm ((paths) nativePath)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  refine (ExecutionState.mapClassical_id actual).symm.trans ?_
  rw [← identity]
  exact recoded

private lemma groupOperand_support_record (quantum : oracles.Interpretation)
    (Reference : Register) {History : Type} [Fintype History]
    (read : History → Label (G := G)) (state : State ctx Reference ((m).HiddenState × History))
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read operand).toFin = read entry.2.2)
    :
    let update := fun entry : Store ctx × ((m).HiddenState × History) =>
      groupRecordLabels (gates := gates) (oracles := oracles) operand operation result
        (entry.1.read operand).toFin entry
    (code).execute (oracleEnvironment (G := G) (gates := gates) quantum) Reference state =
      state.mapClassical update := by
  let environment := oracleEnvironment (G := G) (gates := gates) quantum
  let update := fun entry : Store ctx × ((m).HiddenState × History) =>
    groupRecordLabels (gates := gates) (oracles := oracles) operand operation result
      (entry.1.read operand).toFin entry
  let left := (code).execute environment Reference state
  let right : State ctx Reference ((m).HiddenState × (History × (code).Path)) :=
    state.mapClassical update
  have same (label : Label (G := G)) : left.selectHistory (fun r => read r.2.1) label =
      right.selectHistory (fun r => read r.2.1) label := by
    let selected := state.selectHistory (fun r => read r.2) label
    have labelOn (entry : Store ctx × ((m).HiddenState × History))
        (positive : 0 < (selected.block entry).mass) : (entry.1.read operand).toFin = label := by
      change 0 < ((state.selectClassical (fun r => read r.2.2) label).block entry).mass at positive
      by_cases equal : read entry.2.2 = label
      · rw [ExecutionState.selectClassical_block, ite_eq_left equal] at positive
        exact (fixed entry positive).trans equal
      · rw [ExecutionState.selectClassical_block, ite_eq_right equal,
          DensityOperator.zero_mass] at positive
        exact (lt_irrefl 0 positive).elim
    have first := Circuit.execute_selectHistory (code) environment Reference state read label
    have second := groupOperand_exact_label (gates := gates) operand operation result
      quantum Reference selected label labelOn
    have third : selected.mapClassical
        (groupRecordLabels (gates := gates) (oracles := oracles) operand operation result label) =
        selected.mapClassical update := by
      apply ExecutionState.mapClassical_congr_on_positive
      intro entry positive
      unfold update
      rw [labelOn entry positive]
    have fourth : right.selectHistory (fun r => read r.2.1) label =
        selected.mapClassical update :=
      ExecutionState.mapClassical_selectClassical state update (fun r => read r.2.2.1) label
    exact first.trans (second.trans (third.trans fourth.symm))
  apply ExecutionState.ext
  intro entry
  have recorded := congrArg (fun selected => selected.block entry) (same (read entry.2.2.1))
  simpa only [State.selectHistory, ExecutionState.selectClassical_block, ite_true] using recorded

/-- The actual selector computes its deterministic record even for a mixed input Store. -/
lemma groupOperand_executeRecord (quantum : oracles.Interpretation) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference ((m).HiddenState × History)) :
    (code).execute (oracleEnvironment (G := G) (gates := gates) quantum) Reference state =
      state.mapClassical (fun entry =>
        let next := groupOperandRecord (gates := gates) (oracles := oracles) operand operation
          result (entry.1, entry.2.1)
        (next.1.1, (next.1.2, (entry.2.2, next.2)))) := by
  let environment := oracleEnvironment (G := G) (gates := gates) quantum
  let append (entry : Store ctx × ((m).HiddenState × History)) :=
    (entry.1, (entry.2.1, (entry.2.2, (entry.1.read operand).toFin)))
  let tagged : State ctx Reference ((m).HiddenState × (History × Label (G := G))) :=
    state.mapClassical append
  have labelOn (entry : Store ctx × ((m).HiddenState × (History × Label (G := G))))
      (positive : 0 < (tagged.block entry).mass) : (entry.1.read operand).toFin = entry.2.2.2 := by
    obtain ⟨_, rfl, _⟩ := (ExecutionState.mapClassical_block_mass_pos_iff state append entry).mp
      positive
    rfl
  have exactTagged := groupOperand_support_record (gates := gates) operand operation result
    quantum Reference Prod.snd tagged labelOn
  have withoutTag : tagged.mapHistory (fun r => (r.1, r.2.1)) = state := by
    unfold tagged State.mapHistory
    rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
    exact ExecutionState.mapClassical_id state
  have erase := congrArg (fun next : State ctx Reference
      ((m).HiddenState × ((History × Label (G := G)) × (code).Path)) =>
    next.mapHistory (fun r => (r.1, (r.2.1.1, r.2.2)))) exactTagged
  conv_lhs => rw [← withoutTag, Circuit.execute_mapHistory]
  refine erase.trans ?_
  unfold tagged State.mapHistory
  rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance),
    ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
  exact ExecutionState.executionState_mapClassical_congr state rfl

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
