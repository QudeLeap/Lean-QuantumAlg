/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Circuit.Switch
public import QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Execution.Circuit.Switch
import all QuantumAlg.Core.Execution.Circuit.History
import all QuantumAlg.Core.Execution.Circuit.History.Selection
import all QuantumAlg.Core.Execution.Classical.MapLaws
import all QuantumAlg.Core.Execution.State.History.Selection
import all QuantumAlg.Core.Execution.Time

/-!
# Complete records of finite stored-arm selection

The actual switch has a finite tree of comparisons. Selecting one returned
tag keeps precisely the input blocks with that stored value, followed by
the corresponding child. In particular, the input may mix selector values
with arbitrary reference correlations.
-/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
  {allowAllocation : Bool} {dimension : ℕ+}

/-- The recorded switch arm contributes its exact chronological quantum time. -/
public lemma quantumTime_switch (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation)
    (path : (switch input arms).Path) :
    (switch input arms).quantumTime path =
      (arms (switchPathEquiv input arms path).1).quantumTime
        (switchPathEquiv input arms path).2 := by
  rw [quantumTime, quantumTime, depth, depth, switch_eventDepth]

/-- Recover the actual stored selector, the selected store and the complete comparison path. -/
@[expose] public def switchStoreRecord (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation)
    (step : (i : Fin dimension) → Store pre → Store post × (arms i).Path)
    (store : Store pre) : Store post × (switch input arms).Path :=
  let i := (store.read input).toFin
  let selected := step i store
  (selected.1, (switchPathEquiv input arms).symm ⟨i, selected.2⟩)

/-- Decoding a fixed switch store record gives the exact branch and its child path. -/
public lemma switchStoreRecord_path (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation)
    (step : (i : Fin dimension) → Store pre → Store post × (arms i).Path)
    (store : Store pre) :
    switchPathEquiv input arms (switchStoreRecord input arms step store).2 =
      ⟨(store.read input).toFin, (step (store.read input).toFin store).2⟩ :=
  (switchPathEquiv input arms).apply_symm_apply _

/-- Keep one stored outcome in the original subnormalized state. -/
public def switchInputPart {kind : ProblemKind} {ctx : RuntimeCtx kind}
    (input : CInputRef ctx (.finite dimension))
    {Reference : Register} {H : Type} [Fintype H]
    (state : State ctx Reference H) (value : Fin dimension) : State ctx Reference H :=
  state.selectClassical (fun entry => (entry.1.read input).toFin) value

/-- The selected part preserves each incoming matrix exactly and zeros all other matrices. -/
public lemma switchInputPart_matrix {kind : ProblemKind} {ctx : RuntimeCtx kind}
    (input : CInputRef ctx (.finite dimension))
    {Reference : Register} {H : Type} [Fintype H]
    (state : State ctx Reference H) (value : Fin dimension) (entry : Store ctx × H) :
    ((switchInputPart input state value).block entry).matrix =
      if (entry.1.read input).toFin = value then (state.block entry).matrix else 0 := by
  simp only [switchInputPart, ExecutionState.selectClassical_block,
    apply_ite DensityOperator.matrix, DensityOperator.zero_matrix]

variable (input : CInputRef pre (.finite dimension))
  (arms : Fin dimension → Circuit model pre post allowAllocation)
  (environment : model.Environment) (Reference : Register)
  {H : Type} [Fintype H]

private lemma read_selected {C : Type} [Fintype C] {R : Register}
    (state : ExecutionState C R) (read : C → Fin dimension) (value : Fin dimension)
    (entry : C) (positive : 0 < ((state.selectClassical read value).block entry).mass) :
    read entry = value ∧ 0 < (state.block entry).mass := by
  by_cases eq : read entry = value
  · exact ⟨eq, by simpa only [ExecutionState.selectClassical_block, ite_eq_left eq] using positive⟩
  · simp only [ExecutionState.selectClassical_block, ite_eq_right eq, DensityOperator.zero_mass,
      lt_self_iff_false] at positive

private lemma selectedPath_eq_tag
    (state : State pre Reference (model.HiddenState × (H × Fin dimension)))
    (accurate : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read input).toFin = entry.2.2.2)
    (row : Store post × (model.HiddenState × ((H × Fin dimension) × (switch input arms).Path)))
    (positive : 0 < (((switch input arms).execute environment Reference state).block row).mass) :
    (switchPathEquiv input arms row.2.2.2).1 = row.2.2.1.2 := by
  let i := row.2.2.1.2
  refine switch_path_selector_of_positive_block input arms environment Reference i
    (state.selectHistory (fun record => record.2.2) i) ?_ row ?_
  · intro entry live
    obtain ⟨same, before⟩ := read_selected state (fun entry => entry.2.2.2) i entry live
    exact (accurate entry before).trans same
  · rw [← execute_selectHistory _ environment Reference state Prod.snd i]
    simpa only [State.selectHistory, ExecutionState.selectClassical_block, i, ite_true]
      using positive

private lemma selector_tagged
    (state : State pre Reference (model.HiddenState × (H × Fin dimension)))
    (accurate : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read input).toFin = entry.2.2.2) (value : Fin dimension) :
    ((switch input arms).execute environment Reference state).selectHistory
        (fun row => (switchPathEquiv input arms row.2.2).1) value =
      (switch input arms).execute environment Reference
        (state.selectHistory (fun row => row.2.2) value) := by
  rw [← execute_selectHistory _ environment Reference state Prod.snd value]
  apply ExecutionState.ext
  intro row
  simp only [State.selectHistory, ExecutionState.selectClassical_block]
  by_cases live : 0 < (((switch input arms).execute environment Reference state).block row).mass
  · rw [selectedPath_eq_tag input arms environment Reference state accurate row live]
  · have empty := ExecutionState.block_eq_zero_of_mass_eq_zero
      ((switch input arms).execute environment Reference state) row
      (le_antisymm (le_of_not_gt live) (DensityOperator.mass_nonneg _))
    rw [empty, ite_self, ite_self]

private lemma selector_all (state : State pre Reference (model.HiddenState × H))
    (value : Fin dimension) :
    ((switch input arms).execute environment Reference state).selectHistory
        (fun row => (switchPathEquiv input arms row.2.2).1) value =
      (switch input arms).execute environment Reference (switchInputPart input state value) := by
  let tag (row : Store pre × (model.HiddenState × H)) :=
    (row.1, (row.2.1, (row.2.2, (row.1.read input).toFin)))
  let tagged : State pre Reference (model.HiddenState × (H × Fin dimension)) :=
    state.mapClassical tag
  have accurate (row) (live : 0 < (tagged.block row).mass) :
      (row.1.read input).toFin = row.2.2.2 := by
    obtain ⟨entry, rfl, _⟩ := (ExecutionState.mapClassical_block_mass_pos_iff state tag row).mp live
    rfl
  have erase (s : State pre Reference (model.HiddenState × H)) :
      State.mapHistory (ctx := pre) (Reference := Reference)
        (K := model.HiddenState × H) (s.mapClassical tag)
        (fun row => (row.1, row.2.1)) = s := by
    unfold State.mapHistory
    rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
    exact ExecutionState.mapClassical_id s
  have part : tagged.selectHistory (fun row => row.2.2) value =
      (switchInputPart input state value).mapClassical tag := by
    unfold State.selectHistory tagged
    rw [ExecutionState.mapClassical_selectClassical]
    rfl
  have restricted := selector_tagged input arms environment Reference tagged accurate value
  rw [part] at restricted
  conv => lhs; rw [← erase state]
  conv => rhs; rw [← erase (switchInputPart input state value)]
  rw [execute_mapHistory _ environment Reference _ Prod.fst,
    execute_mapHistory _ environment Reference _ Prod.fst, State.selectHistory_mapHistory]
  exact congrArg (fun result => State.mapHistory (ctx := post) (Reference := Reference)
    (K := model.HiddenState × (H × (switch input arms).Path)) result
    (fun row => (row.1, (row.2.1.1, row.2.2)))) restricted

/-- For any mixed input, each full output block equals the same child block with its
selector fixed at the input. The output record contains the caller, services, all previous
history and the complete dependent child path. -/
public lemma switch_execute_mixed_selector (value : Fin dimension)
    (state : State pre Reference (model.HiddenState × H))
    (record : Store post × (model.HiddenState × (H × ((i : Fin dimension) × (arms i).Path))))
    (selected : record.2.2.2.1 = value) :
    ((@ExecutionState.mapClassical _
        (Store post × (model.HiddenState × (H × ((i : Fin dimension) × (arms i).Path)))) _ _
        (post.register.prod Reference) (Classical.decEq _)
        ((switch input arms).execute environment Reference state)
        (fun row => (row.1, (row.2.1, (row.2.2.1, switchPathEquiv input arms row.2.2.2))))).block
        record) =
      (@ExecutionState.mapClassical _
        (Store post × (model.HiddenState × (H × ((i : Fin dimension) × (arms i).Path)))) _ _
        (post.register.prod Reference) (Classical.decEq _)
        ((arms value).execute environment Reference (switchInputPart input state value))
        (fun row => (row.1, (row.2.1, (row.2.2.1,
          (⟨value, row.2.2.2⟩ : (i : Fin dimension) × (arms i).Path)))))).block record := by
  let decode (row : Store post × (model.HiddenState × (H × (switch input arms).Path))) :=
    (row.1, (row.2.1, (row.2.2.1, switchPathEquiv input arms row.2.2.2)))
  let out := @ExecutionState.mapClassical _ _ _ _ (post.register.prod Reference)
    (Classical.decEq _) ((switch input arms).execute environment Reference state) decode
  have target : (out.selectClassical (fun row => row.2.2.2.1) value).block record =
      out.block record := by
    rw [ExecutionState.selectClassical_block, ite_eq_left selected]
  have eq := switch_execute_fixed_selector input arms environment Reference value
    (switchInputPart input state value)
    (fun entry positive =>
      (read_selected state (fun row => (row.1.read input).toFin) value entry positive).1)
  refine target.symm.trans ?_
  unfold out
  rw [@ExecutionState.mapClassical_selectClassical _ _ _ _ _ _ (Classical.decEq _) _]
  change (@ExecutionState.mapClassical _ _ _ _ (post.register.prod Reference) (Classical.decEq _)
    (((switch input arms).execute environment Reference state).selectHistory
      (fun row => (switchPathEquiv input arms row.2.2).1) value) decode).block record = _
  rw [selector_all]
  exact congrArg (fun output => output.block record) eq

end

end QuantumAlg.Circuit
