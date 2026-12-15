/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Circuit
public import QuantumAlg.Core.Execution.Trace
public import QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Execution.Circuit
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.State.History
import all QuantumAlg.Core.Execution.Circuit.History
import all QuantumAlg.Core.Execution.Circuit.History.Selection
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Classical.MapLaws
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# Finite stored-arm selection

A positive finite switch is expanded at construction time into nested
`ifOutcome` instructions. Every comparison retains two concrete subtrees;
the last arm is the default. The resulting syntax stores no value-to-circuit
callback. Complete switch paths are in bijection with a selected arm and its
complete child path, and all path accounting comes from that same child.
-/

namespace QuantumAlg.Circuit

variable {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
  {allowAllocation : Bool} {dimension : ℕ+}

private def switchWithTargets (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation) :
    (remaining : Nat) → (Fin (remaining + 1) → Fin dimension) →
      Circuit model pre post allowAllocation
  | 0, targets => arms (targets 0)
  | remaining + 1, targets =>
      .ifOutcome input (targets 0) (arms (targets 0))
        (switchWithTargets input arms remaining (fun index => targets index.succ))

private def switchIndexEquiv (dimension : ℕ+) :
    Fin ((dimension : Nat) - 1 + 1) ≃ Fin dimension where
  toFun := Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt dimension.property))
  invFun := Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt dimension.property)).symm
  left_inv := by intro index; apply Fin.ext; rfl
  right_inv := by intro index; apply Fin.ext; rfl

/-- Store every finite arm in an ordered tree of two-child outcome comparisons. -/
public def switch (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation) :
    Circuit model pre post allowAllocation :=
  switchWithTargets input arms ((dimension : Nat) - 1) (switchIndexEquiv dimension)

/-- A one-valued result needs no comparison and executes its sole stored arm. -/
@[simp] public lemma switch_one (input : CInputRef pre (.finite 1))
    (arms : Fin 1 → Circuit model pre post allowAllocation) :
    switch input arms = arms 0 := by
  rfl

private def switchDecode (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation) :
    (remaining : Nat) → (targets : Fin (remaining + 1) → Fin dimension) →
      (switchWithTargets input arms remaining targets).Path →
        (index : Fin (remaining + 1)) × (arms (targets index)).Path
  | 0 => fun _ path => ⟨0, path⟩
  | remaining + 1 => fun targets path =>
      match path with
      | Sum.inl child => ⟨0, child⟩
      | Sum.inr child =>
          let selected := switchDecode input arms remaining
            (fun index => targets index.succ) child
          ⟨selected.1.succ, selected.2⟩

private def switchEncode (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation) :
    (remaining : Nat) → (targets : Fin (remaining + 1) → Fin dimension) →
      (index : Fin (remaining + 1)) → (arms (targets index)).Path →
        (switchWithTargets input arms remaining targets).Path
  | 0, _, index => by
      have zero : index = 0 := Fin.eq_zero index
      subst index
      exact fun path => path
  | remaining + 1, targets, index =>
      Fin.cases
        (motive := fun index => (arms (targets index)).Path →
          (switchWithTargets input arms (remaining + 1) targets).Path)
        (fun path => Sum.inl path)
        (fun next path => Sum.inr
          (switchEncode input arms remaining (fun index => targets index.succ) next path))
        index

private lemma switchDecode_encode (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation) (remaining : Nat) :
    ∀ (targets : Fin (remaining + 1) → Fin dimension)
      (index : Fin (remaining + 1)) (path : (arms (targets index)).Path),
      switchDecode input arms remaining targets
          (switchEncode input arms remaining targets index path) = ⟨index, path⟩ := by
  induction remaining with
  | zero =>
      intro targets index path
      have zero : index = 0 := Fin.eq_zero index
      subst index
      rfl
  | succ remaining ih =>
      intro targets index
      refine Fin.cases ?_ (fun next => ?_) index
      · intro path
        rfl
      · intro path
        exact congrArg
          (fun selected : (index : Fin (remaining + 1)) ×
              (arms (targets index.succ)).Path =>
            (⟨selected.1.succ, selected.2⟩ :
              (index : Fin (remaining + 1 + 1)) × (arms (targets index)).Path))
          (ih (fun index => targets index.succ) next path)

private lemma switchEncode_decode (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation) (remaining : Nat) :
    ∀ (targets : Fin (remaining + 1) → Fin dimension)
      (path : (switchWithTargets input arms remaining targets).Path),
      switchEncode input arms remaining targets
        (switchDecode input arms remaining targets path).1
        (switchDecode input arms remaining targets path).2 = path := by
  induction remaining with
  | zero => intro targets path; rfl
  | succ remaining ih =>
      intro targets path
      cases path with
      | inl path => rfl
      | inr path =>
          exact congrArg Sum.inr (ih (fun index => targets index.succ) path)

private def switchWithTargetsPathEquiv (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation)
    (remaining : Nat) (targets : Fin (remaining + 1) → Fin dimension) :
    (switchWithTargets input arms remaining targets).Path ≃
      ((index : Fin (remaining + 1)) × (arms (targets index)).Path) where
  toFun := switchDecode input arms remaining targets
  invFun := fun selected => switchEncode input arms remaining targets selected.1 selected.2
  left_inv := switchEncode_decode input arms remaining targets
  right_inv := fun ⟨index, path⟩ => switchDecode_encode input arms remaining targets index path

/-- Every switch path identifies exactly one arm and that arm's complete child path. -/
public def switchPathEquiv (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation) :
    (switch input arms).Path ≃ ((index : Fin dimension) × (arms index).Path) :=
  (switchWithTargetsPathEquiv input arms ((dimension : Nat) - 1)
    (switchIndexEquiv dimension)).trans
      (Equiv.sigmaCongrLeft (β := fun index => (arms index).Path) (switchIndexEquiv dimension))

private lemma switchWithTargets_selected (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation) (remaining : Nat) :
    ∀ (targets : Fin (remaining + 1) → Fin dimension)
      (path : (switchWithTargets input arms remaining targets).Path),
      let selected := switchDecode input arms remaining targets path
      (switchWithTargets input arms remaining targets).eventTrace path =
          (arms (targets selected.1)).eventTrace selected.2 ∧
        (switchWithTargets input arms remaining targets).visitedContexts path =
          (arms (targets selected.1)).visitedContexts selected.2 ∧
        (switchWithTargets input arms remaining targets).eventDepth path =
          (arms (targets selected.1)).eventDepth selected.2 := by
  induction remaining with
  | zero => intro targets path; exact ⟨rfl, rfl, rfl⟩
  | succ remaining ih =>
      intro targets path
      cases path with
      | inl path => exact ⟨rfl, rfl, rfl⟩
      | inr path => exact ih (fun index => targets index.succ) path

/-- The selected arm contributes all and only the actual switch events. -/
public lemma switch_eventTrace (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation)
    (path : (switch input arms).Path) :
    (switch input arms).eventTrace path =
      (arms (switchPathEquiv input arms path).1).eventTrace
        (switchPathEquiv input arms path).2 :=
  (switchWithTargets_selected input arms ((dimension : Nat) - 1)
    (switchIndexEquiv dimension) path).1

/-- The selected arm retains its exact physical context trajectory. -/
public lemma switch_visitedContexts (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation)
    (path : (switch input arms).Path) :
    (switch input arms).visitedContexts path =
      (arms (switchPathEquiv input arms path).1).visitedContexts
        (switchPathEquiv input arms path).2 :=
  (switchWithTargets_selected input arms ((dimension : Nat) - 1)
    (switchIndexEquiv dimension) path).2.1

/-- The switch preserves the complete selected arm's dependency expression. -/
public lemma switch_eventDepth (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation)
    (path : (switch input arms).Path) :
    (switch input arms).eventDepth path =
      (arms (switchPathEquiv input arms path).1).eventDepth
        (switchPathEquiv input arms path).2 :=
  (switchWithTargets_selected input arms ((dimension : Nat) - 1)
    (switchIndexEquiv dimension) path).2.2

/-- Failure of every preceding finite comparison identifies the unique last/default value. -/
public lemma switch_default_index (value : Fin dimension)
    (notEarlier : ∀ index : Fin ((dimension : Nat) - 1), value.val ≠ index.val) :
    value.val = (dimension : Nat) - 1 := by
  have positive := dimension.property
  have bounded := value.isLt
  by_contra notLast
  have earlier : value.val < (dimension : Nat) - 1 := by omega
  exact notEarlier ⟨value.val, earlier⟩ rfl

noncomputable section

open Execution
open scoped BigOperators

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma switch_select_of_fixed {C D : Type} [Fintype C] [DecidableEq D]
    {R : Register} (state : ExecutionState C R) (read : C → D) (value selected : D)
    (fixed : ∀ entry, 0 < (state.block entry).mass → read entry = value) :
    state.selectClassical read selected =
      if value = selected then state else ExecutionState.zero := by
  by_cases same : value = selected
  · rw [ite_eq_left same]
    apply ExecutionState.ext
    intro entry
    by_cases positive : 0 < (state.block entry).mass
    · rw [ExecutionState.selectClassical_block, fixed entry positive, same, ite_eq_left rfl]
    · have empty := state.block_eq_zero_of_mass_eq_zero entry
        (le_antisymm (le_of_not_gt positive) (state.block entry).mass_nonneg)
      simp only [ExecutionState.selectClassical_block, empty, ite_self]
  · rw [ite_eq_right same]
    apply ExecutionState.ext
    intro entry
    by_cases positive : 0 < (state.block entry).mass
    · rw [ExecutionState.selectClassical_block, fixed entry positive, ite_eq_right same]
      rfl
    · have empty := state.block_eq_zero_of_mass_eq_zero entry
        (le_antisymm (le_of_not_gt positive) (state.block entry).mass_nonneg)
      simp only [ExecutionState.selectClassical_block, empty, ite_self,
        ExecutionState.zero_block]

private lemma switch_execute_zero (code : Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register)
    {H : Type} [Fintype H] :
    code.execute environment Reference
        (ExecutionState.zero : State pre Reference (model.HiddenState × H)) =
      ExecutionState.zero := by
  apply ExecutionState.ext
  intro entry
  have bound := (code.execute environment Reference
    (ExecutionState.zero : State pre Reference (model.HiddenState × H))).block_mass_le entry
  rw [execute_mass, ExecutionState.zero_mass] at bound
  exact DensityOperator.eq_zero_of_mass_eq_zero _
    (le_antisymm bound (DensityOperator.mass_nonneg _))

private lemma switch_mapHistory_zero {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {H K : Type} [Fintype H] [Fintype K] (update : H → K) :
    State.mapHistory (ctx := ctx) (Reference := Reference)
        (ExecutionState.zero : State ctx Reference H) update = ExecutionState.zero := by
  apply ExecutionState.ext
  intro entry
  apply DensityOperator.ext
  simp only [State.mapHistory, ExecutionState.mapClassical_block_matrix,
    ExecutionState.zero_block, DensityOperator.zero_matrix, ite_self,
    Finset.sum_const_zero]

private lemma switch_mapHistory_identity {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {H : Type} [Fintype H] (state : State ctx Reference H) :
    State.mapHistory (ctx := ctx) (Reference := Reference) state (fun history => history) =
      state := by
  apply ExecutionState.ext
  intro entry
  apply DensityOperator.ext
  simp only [State.mapHistory, ExecutionState.mapClassical_block_matrix]
  simp

/-- The same complete record map is independent of its equality-decision implementation. -/
private lemma switch_mapHistory_eq_mapClassical {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {H K : Type} [Fintype H] [Fintype K]
    {decision : DecidableEq (Store ctx × K)}
    (state : State ctx Reference H) (update : H → K) :
    State.mapHistory (ctx := ctx) (Reference := Reference) state update =
      @ExecutionState.mapClassical (Store ctx × H) (Store ctx × K) _ _
        (ctx.register.prod Reference) decision state
          (fun record => (record.1, update record.2)) := by
  unfold State.mapHistory
  exact ExecutionState.executionState_mapClassical_congr state rfl

/-- Private history equalities expose the same full records through the public state API. -/
private lemma switch_history_maps_public {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {H J K : Type} [Fintype H] [Fintype J] [Fintype K]
    {leftDecision rightDecision : DecidableEq (Store ctx × K)}
    (left : State ctx Reference H) (right : State ctx Reference J)
    (first : H → K) (second : J → K)
    (agreement : State.mapHistory left first = State.mapHistory right second) :
    @ExecutionState.mapClassical (Store ctx × H) (Store ctx × K) _ _
        (ctx.register.prod Reference) leftDecision left (fun record => (record.1, first record.2)) =
      @ExecutionState.mapClassical (Store ctx × J) (Store ctx × K) _ _
        (ctx.register.prod Reference) rightDecision right
          (fun record => (record.1, second record.2)) :=
  (switch_mapHistory_eq_mapClassical left first).symm.trans
    (agreement.trans (switch_mapHistory_eq_mapClassical right second))

/-- Positive mapped blocks have positive complete source records, for every decision instance. -/
private lemma switch_mapHistory_positive {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {H K : Type} [Fintype H] [Fintype K]
    (state : State ctx Reference H) (update : H → K) (result : Store ctx × K) :
    0 < ((State.mapHistory state update).block result).mass ↔
      ∃ original : Store ctx × H,
        (original.1, update original.2) = result ∧ 0 < (state.block original).mass := by
  rw [switch_mapHistory_eq_mapClassical (decision := inferInstance)]
  exact ExecutionState.mapClassical_block_mass_pos_iff state
    (fun record => (record.1, update record.2)) result

private lemma switch_execute_ifOutcome_fixed
    (input : CInputRef pre (.finite dimension)) (target value : Fin dimension)
    (whenEqual whenOther : Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register)
    {H : Type} [Fintype H]
    (state : State pre Reference (model.HiddenState × H))
    (fixed : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read input).toFin = value) :
    (Circuit.ifOutcome input target whenEqual whenOther).execute environment Reference state =
      if value = target then
        (whenEqual.execute environment Reference state).mapHistory
          (fun record => (record.1, (record.2.1, Sum.inl record.2.2)))
      else
        (whenOther.execute environment Reference state).mapHistory
          (fun record => (record.1, (record.2.1, Sum.inr record.2.2))) := by
  have selection (choice : Bool) := switch_select_of_fixed state
    (fun entry => decide ((entry.1.read input).toFin = target))
    (decide (value = target)) choice (by
      intro entry positive
      rw [fixed entry positive])
  apply ExecutionState.ext
  intro result
  apply DensityOperator.ext
  change (∑ choice : Bool,
    ((match choice with
      | true => (whenEqual.execute environment Reference
          (state.selectClassical
            (fun entry => decide ((entry.1.read input).toFin = target)) choice)).mapHistory
              (fun record => (record.1, (record.2.1, Sum.inl record.2.2)))
      | false => (whenOther.execute environment Reference
          (state.selectClassical
            (fun entry => decide ((entry.1.read input).toFin = target)) choice)).mapHistory
              (fun record => (record.1, (record.2.1, Sum.inr record.2.2)))).block
                result).matrix) = _
  simp only [selection, Fintype.sum_bool]
  by_cases same : value = target
  · simp only [same, decide_true, Bool.true_eq_false, ite_false, ite_true,
      switch_execute_zero, switch_mapHistory_zero, ExecutionState.zero_block,
      DensityOperator.zero_matrix, add_zero]
  · simp only [same, decide_false, Bool.false_eq_true, ite_false, ite_true,
      switch_execute_zero, switch_mapHistory_zero, ExecutionState.zero_block,
      DensityOperator.zero_matrix, zero_add]

private lemma switchWithTargets_execute_fixed
    (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register) (remaining : Nat) :
    ∀ (targets : Fin (remaining + 1) → Fin dimension)
      (_ : Function.Injective targets) (selected : Fin (remaining + 1))
      {H : Type} [Fintype H] (state : State pre Reference (model.HiddenState × H)),
      (∀ entry, 0 < (state.block entry).mass →
        (entry.1.read input).toFin = targets selected) →
      (switchWithTargets input arms remaining targets).execute environment Reference state =
        ((arms (targets selected)).execute environment Reference state).mapHistory
          (fun record => (record.1, (record.2.1,
            switchEncode input arms remaining targets selected record.2.2))) := by
  induction remaining with
  | zero =>
      intro targets _ selected H _ state _
      have selectedZero : selected = 0 := Fin.eq_zero selected
      subst selected
      change (arms (targets 0)).execute environment Reference state =
        ((arms (targets 0)).execute environment Reference state).mapHistory
          (fun history => history)
      exact (switch_mapHistory_identity _).symm
  | succ remaining ih =>
      intro targets injective selected H _ state
      refine Fin.cases ?_ (fun next => ?_) selected
      · intro fixed
        change (Circuit.ifOutcome input (targets 0) (arms (targets 0))
          (switchWithTargets input arms remaining (fun index => targets index.succ))).execute
            environment Reference state = _
        rw [switch_execute_ifOutcome_fixed input (targets 0) (targets 0) _ _
          environment Reference state fixed, ite_eq_left rfl]
        rfl
      · intro fixed
        have different : targets next.succ ≠ targets 0 := by
          intro equality
          have impossible := congrArg Fin.val (injective equality)
          exact Nat.succ_ne_zero next.val impossible
        have tailInjective :
            Function.Injective (fun (index : Fin (remaining + 1)) => targets index.succ) :=
          fun first second equality => Fin.succ_injective _ (injective equality)
        change (Circuit.ifOutcome input (targets 0) (arms (targets 0))
          (switchWithTargets input arms remaining (fun index => targets index.succ))).execute
            environment Reference state = _
        rw [switch_execute_ifOutcome_fixed input (targets 0) (targets next.succ) _ _
          environment Reference state fixed, ite_eq_right different,
          ih (fun index => targets index.succ) tailInjective next state fixed,
          State.mapHistory_comp]
        rfl

private lemma switchPathEquiv_encode
    (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation)
    (selected : Fin ((dimension : Nat) - 1 + 1))
    (path : (arms (switchIndexEquiv dimension selected)).Path) :
    switchPathEquiv input arms
        (switchEncode input arms ((dimension : Nat) - 1)
          (switchIndexEquiv dimension) selected path) =
      ⟨switchIndexEquiv dimension selected, path⟩ := by
  change (Equiv.sigmaCongrLeft (β := fun index => (arms index).Path)
    (switchIndexEquiv dimension))
      (switchDecode input arms ((dimension : Nat) - 1) (switchIndexEquiv dimension)
        (switchEncode input arms ((dimension : Nat) - 1)
          (switchIndexEquiv dimension) selected path)) = _
  rw [switchDecode_encode]
  rfl

/-- On a definite actual input-selector fiber, decoding the switch history gives exactly the
selected body's complete execution. Prior history, service state and the full quantum/Reference
block are retained. No normalization is required, and zero input blocks impose no promise. -/
private lemma switch_execute_fixed_selector_history
    (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register) (value : Fin dimension)
    {H : Type} [Fintype H]
    (state : State pre Reference (model.HiddenState × H))
    (fixed : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read input).toFin = value) :
    State.mapHistory (ctx := post) (Reference := Reference)
        (K := model.HiddenState × (H × ((index : Fin dimension) × (arms index).Path)))
        ((switch input arms).execute environment Reference state)
        (fun record => (record.1, (record.2.1, switchPathEquiv input arms record.2.2))) =
      State.mapHistory (ctx := post) (Reference := Reference)
        (K := model.HiddenState × (H × ((index : Fin dimension) × (arms index).Path)))
        ((arms value).execute environment Reference state)
        (fun record => (record.1, (record.2.1,
          (⟨value, record.2.2⟩ : (index : Fin dimension) × (arms index).Path)))) := by
  let selected := (switchIndexEquiv dimension).symm value
  have selectedValue : switchIndexEquiv dimension selected = value :=
    (switchIndexEquiv dimension).apply_symm_apply value
  have fixedSelected : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read input).toFin = switchIndexEquiv dimension selected := by
    intro entry positive
    exact (fixed entry positive).trans selectedValue.symm
  have executed := switchWithTargets_execute_fixed input arms environment Reference
    ((dimension : Nat) - 1) (switchIndexEquiv dimension)
      (switchIndexEquiv dimension).injective selected state fixedSelected
  change State.mapHistory (ctx := post) (Reference := Reference)
      ((switchWithTargets input arms ((dimension : Nat) - 1)
        (switchIndexEquiv dimension)).execute environment Reference state) _ = _
  rw [executed]
  unfold State.mapHistory
  rw [ExecutionState.executionState_mapClassical_comp_instances
    (result := Classical.decEq _)]
  rw [← selectedValue]
  apply ExecutionState.executionState_mapClassical_congr
  funext record
  simp only [Function.comp_apply, switchPathEquiv_encode]

/-- Public complete-record form of fixed-selector switch execution. -/
public lemma switch_execute_fixed_selector
    (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register) (value : Fin dimension)
    {H : Type} [Fintype H]
    (state : State pre Reference (model.HiddenState × H))
    (fixed : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read input).toFin = value) :
    @ExecutionState.mapClassical _
        (Store post × (model.HiddenState × (H × ((index : Fin dimension) × (arms index).Path)))) _ _
        (post.register.prod Reference) (Classical.decEq _)
        ((switch input arms).execute environment Reference state)
        (fun record => (record.1, (record.2.1, (record.2.2.1,
          switchPathEquiv input arms record.2.2.2)))) =
      @ExecutionState.mapClassical _
        (Store post × (model.HiddenState × (H × ((index : Fin dimension) × (arms index).Path)))) _ _
        (post.register.prod Reference) (Classical.decEq _)
        ((arms value).execute environment Reference state)
        (fun record => (record.1, (record.2.1, (record.2.2.1,
          (⟨value, record.2.2.2⟩ : (index : Fin dimension) × (arms index).Path))))) := by
  exact switch_history_maps_public
    ((switch input arms).execute environment Reference state)
    ((arms value).execute environment Reference state)
    (fun record => (record.1, (record.2.1, switchPathEquiv input arms record.2.2)))
    (fun record => (record.1, (record.2.1,
      (⟨value, record.2.2⟩ : (index : Fin dimension) × (arms index).Path))))
    (switch_execute_fixed_selector_history input arms environment Reference value state fixed)

/-- Every positive complete switch block selects the value actually present on its initial
input fiber. This assertion is about the complete child path, not merely its outer tag. -/
public lemma switch_path_selector_of_positive_block
    (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register) (value : Fin dimension)
    {H : Type} [Fintype H]
    (state : State pre Reference (model.HiddenState × H))
    (fixed : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read input).toFin = value)
    (result : Store post × (model.HiddenState × (H × (switch input arms).Path)))
    (positive : 0 < (((switch input arms).execute environment Reference state).block result).mass) :
    (switchPathEquiv input arms result.2.2.2).1 = value := by
  let selected := (switchIndexEquiv dimension).symm value
  have selectedValue : switchIndexEquiv dimension selected = value :=
    (switchIndexEquiv dimension).apply_symm_apply value
  have fixedSelected : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read input).toFin = switchIndexEquiv dimension selected := by
    intro entry positive
    exact (fixed entry positive).trans selectedValue.symm
  have executed := switchWithTargets_execute_fixed input arms environment Reference
    ((dimension : Nat) - 1) (switchIndexEquiv dimension)
      (switchIndexEquiv dimension).injective selected state fixedSelected
  change 0 < (((switchWithTargets input arms ((dimension : Nat) - 1)
    (switchIndexEquiv dimension)).execute environment Reference state).block result).mass
      at positive
  rw [executed] at positive
  obtain ⟨original, mapped, _⟩ :=
    (switch_mapHistory_positive
      ((arms (switchIndexEquiv dimension selected)).execute environment Reference state)
      (fun record => (record.1, (record.2.1,
        switchEncode input arms ((dimension : Nat) - 1)
          (switchIndexEquiv dimension) selected record.2.2))) result).mp positive
  have pathEquality := congrArg
    (fun record : Store post × (model.HiddenState × (H × (switch input arms).Path)) =>
      record.2.2.2) mapped
  have selectedEquality := congrArg (fun path => (switchPathEquiv input arms path).1)
    pathEquality
  rw [switchPathEquiv_encode] at selectedEquality
  exact selectedEquality.symm.trans selectedValue

/-- The resource-support predicate of a real run cannot select a different arm on a definite
initial-selector fiber. The initial store remains a mathematical history of the same execution. -/
public lemma switch_supports_selector {outputShape : CShape}
    (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation)
    (output : Output post outputShape)
    (environment : model.Environment) (Reference : Register) (value : Fin dimension)
    (state : ExecutionState (Store pre × model.HiddenState)
      (Register.prod pre.register Reference))
    (fixed : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read input).toFin = value)
    (path : (switch input arms).Path)
    (supported : (AlgorithmRun.mk (switch input arms) output).Supports
      environment Reference state path) :
    (switchPathEquiv input arms path).1 = value := by
  let tagged := state.mapClassical (fun entry => (entry.1, (entry.2, entry.1)))
  have fixedTagged : ∀ entry, 0 < (tagged.block entry).mass →
      (entry.1.read input).toFin = value := by
    intro entry positive
    obtain ⟨original, mapped, positiveOriginal⟩ :=
      (ExecutionState.mapClassical_block_mass_pos_iff state
        (fun original => (original.1, (original.2, original.1))) entry).mp positive
    have storeEquality := congrArg Prod.fst mapped
    exact storeEquality ▸ fixed original positiveOriginal
  change 0 < ((((switch input arms).execute environment Reference tagged).mapClassical
    (fun record => record.2.2.2)).block path).mass at supported
  obtain ⟨record, selectedPath, positive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff
      ((switch input arms).execute environment Reference tagged)
      (fun record => record.2.2.2) path).mp supported
  exact selectedPath ▸ switch_path_selector_of_positive_block input arms environment
    Reference value tagged fixedTagged record positive

end

end QuantumAlg.Circuit
