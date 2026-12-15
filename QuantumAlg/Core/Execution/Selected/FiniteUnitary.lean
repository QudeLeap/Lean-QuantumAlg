/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Circuit.Switch
public import QuantumAlg.Core.Execution.Circuit.Local
import all QuantumAlg.Core.Execution.Circuit.Switch
import all QuantumAlg.Core.Execution.Circuit.History
import all QuantumAlg.Core.Execution.Circuit.History.Selection
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.State.History
import all QuantumAlg.Core.Execution.State.History.Selection
import all QuantumAlg.Core.Execution.Classical.Pushforward.Unitary
import all QuantumAlg.Core.Algorithm.ExecutionState.Map.Support
import all QuantumAlg.Core.Algorithm.ExecutionState.Unitary
import all QuantumAlg.Core.Execution.Quantum.HistorySelection
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Basis.Seeded
import all QuantumAlg.Core.Execution.MarginalLaws

/-!
# Stored finite unitary arms and complete execution records

The positive finite scale determines every stored arm before execution. The
actual cell selects its arm separately for each complete classical block.
A full switch path retains the chosen finite index and the entire child path,
including the sole default arm at dimension one. The canonical path below is
only the path of the actual selected unitary; it does not compress raw values.
-/

namespace QuantumAlg.Circuit

noncomputable section

open Execution

variable {allowAllocation : Bool} {dimension : ℕ+}
variable {gates : GateModel} {oracles : OracleModel}
  {operations : ClassicalOpModel} {classicalOracles : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

local instance (priority := high) {α : Type} : DecidableEq α := Classical.decEq α
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

/-- Store a native unitary word for each value of the positive finite cell. -/
@[expose]
public def finiteSelectedUnitary (input : CInputRef ctx (.finite dimension))
    (program : Fin dimension → UnitaryCircuit gates oracles ctx.quantumLayout) :
    Circuit (.quantum gates oracles operations classicalOracles) ctx ctx allowAllocation :=
  switch input (fun index => .unitary (program index))

/-- A one-valued cell executes its sole native word without a comparison. -/
@[simp] public lemma finiteSelectedUnitary_one (input : CInputRef ctx (.finite 1))
    (program : Fin 1 → UnitaryCircuit gates oracles ctx.quantumLayout) :
    finiteSelectedUnitary (allowAllocation := allowAllocation)
      (operations := operations) (classicalOracles := classicalOracles) input program =
        Circuit.unitary (program 0) := by
  exact switch_one (model := .quantum gates oracles operations classicalOracles)
    (allowAllocation := allowAllocation) input (fun index => .unitary (program index))

/-- Decode a complete switch path without identifying distinct stored values. -/
public def finiteSelectedValue (input : CInputRef ctx (.finite dimension))
    (program : Fin dimension → UnitaryCircuit gates oracles ctx.quantumLayout)
    (path : (finiteSelectedUnitary (allowAllocation := allowAllocation)
      (operations := operations) (classicalOracles := classicalOracles) input program).Path) :
    Fin dimension :=
  (switchPathEquiv input (fun index => Circuit.unitary (allowAllocation := allowAllocation)
    (operations := operations) (classicalOracles := classicalOracles) (program index)) path).1

/-- Encode the actual stored index and the complete, unit-valued native-word path. -/
public def finiteSelectedPath (input : CInputRef ctx (.finite dimension))
    (program : Fin dimension → UnitaryCircuit gates oracles ctx.quantumLayout)
    (value : Fin dimension) :
    (finiteSelectedUnitary (allowAllocation := allowAllocation)
      (operations := operations) (classicalOracles := classicalOracles) input program).Path :=
  (switchPathEquiv input (fun index => Circuit.unitary (allowAllocation := allowAllocation)
    (operations := operations) (classicalOracles := classicalOracles) (program index))).symm
      ⟨value, ()⟩

/-- Every nominal finite value is retained by its actual native-word path. -/
@[simp] public lemma finiteSelectedValue_path (input : CInputRef ctx (.finite dimension))
    (program : Fin dimension → UnitaryCircuit gates oracles ctx.quantumLayout)
    (value : Fin dimension) :
    finiteSelectedValue (allowAllocation := allowAllocation)
      (operations := operations) (classicalOracles := classicalOracles) input program
      (finiteSelectedPath input program value) = value := by
  simp only [finiteSelectedValue, finiteSelectedPath, Equiv.apply_symm_apply]

/-- A stored arm contributes precisely its own native events. -/
public lemma finiteSelectedUnitary_eventTrace (input : CInputRef ctx (.finite dimension))
    (program : Fin dimension → UnitaryCircuit gates oracles ctx.quantumLayout)
    (path : (finiteSelectedUnitary (allowAllocation := allowAllocation)
      (operations := operations) (classicalOracles := classicalOracles) input program).Path) :
    (finiteSelectedUnitary input program).eventTrace path =
      (program (finiteSelectedValue input program path)).eventTrace operations classicalOracles :=
  switch_eventTrace (model := .quantum gates oracles operations classicalOracles)
    (pre := ctx) (post := ctx) (allowAllocation := allowAllocation) input
    (fun index => Circuit.unitary (allowAllocation := allowAllocation)
      (operations := operations) (classicalOracles := classicalOracles) (program index)) path

/-- Finite selection preserves the actual selected native dependency tree. -/
public lemma finiteSelectedUnitary_eventDepth (input : CInputRef ctx (.finite dimension))
    (program : Fin dimension → UnitaryCircuit gates oracles ctx.quantumLayout)
    (path : (finiteSelectedUnitary (allowAllocation := allowAllocation)
      (operations := operations) (classicalOracles := classicalOracles) input program).Path) :
    (finiteSelectedUnitary input program).eventDepth path =
      (program (finiteSelectedValue input program path)).eventDepth operations classicalOracles :=
  switch_eventDepth (model := .quantum gates oracles operations classicalOracles)
    (pre := ctx) (post := ctx) (allowAllocation := allowAllocation) input
    (fun index => Circuit.unitary (allowAllocation := allowAllocation)
      (operations := operations) (classicalOracles := classicalOracles) (program index)) path

/-- All stored native words retain the same complete live context. -/
public lemma finiteSelectedUnitary_visitedContexts (input : CInputRef ctx (.finite dimension))
    (program : Fin dimension → UnitaryCircuit gates oracles ctx.quantumLayout)
    (path : (finiteSelectedUnitary (allowAllocation := allowAllocation)
      (operations := operations) (classicalOracles := classicalOracles) input program).Path) :
    (finiteSelectedUnitary input program).visitedContexts path = [ctx] :=
  switch_visitedContexts (model := .quantum gates oracles operations classicalOracles)
    (pre := ctx) (post := ctx) (allowAllocation := allowAllocation) input
    (fun index => Circuit.unitary (allowAllocation := allowAllocation)
      (operations := operations) (classicalOracles := classicalOracles) (program index)) path

/-- Every partially expanded finite tree retains only its local native arms. -/
private lemma finiteSelectedTargets_isLocal (input : CInputRef ctx (.finite dimension))
    (program : Fin dimension → UnitaryCircuit gates oracles ctx.quantumLayout)
    (remaining : Nat) (targets : Fin (remaining + 1) → Fin dimension) :
    (switchWithTargets (model := .quantum gates oracles operations classicalOracles)
      (allowAllocation := allowAllocation) input (fun index => .unitary (program index))
      remaining targets).IsLocal := by
  induction remaining with
  | zero => trivial
  | succ remaining induction => exact ⟨trivial, induction _⟩

/-- Every stored native arm and comparison belongs to the same local syntax fragment. -/
public lemma finiteSelectedUnitary_isLocal (input : CInputRef ctx (.finite dimension))
    (program : Fin dimension → UnitaryCircuit gates oracles ctx.quantumLayout) :
    (finiteSelectedUnitary (allowAllocation := allowAllocation)
      (operations := operations) (classicalOracles := classicalOracles) input program).IsLocal := by
  exact finiteSelectedTargets_isLocal input program ((dimension : Nat) - 1)
    (switchIndexEquiv dimension)

/-- On a known selector fiber, the native word executes with its actual switch path. -/
private lemma finiteSelectedUnitary_execute_fixed
    (input : CInputRef ctx (.finite dimension))
    (program : Fin dimension → UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations classicalOracles).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (classicalOracles.HiddenState × History)) (value : Fin dimension)
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read input).toFin = value) :
    (finiteSelectedUnitary (allowAllocation := allowAllocation) input program).execute
      environment Reference state =
    @ExecutionState.mapClassical _ _ _ _ (ctx.register.prod Reference) (Classical.decEq _)
      (state.applyUnitary fun _ => UnitaryOperator.prodTensor ((program value).matrix
        environment.quantum) (1 : UnitaryOperator Reference))
      (fun entry => (entry.1, (entry.2.1, (entry.2.2,
        finiteSelectedPath (allowAllocation := allowAllocation)
          (operations := operations) (classicalOracles := classicalOracles)
          input program value)))) := by
  let arms (index : Fin dimension) :
      Circuit (.quantum gates oracles operations classicalOracles) ctx ctx allowAllocation :=
    .unitary (program index)
  let paths := switchPathEquiv input arms
  let executed := (switch input arms).execute environment Reference state
  let decode : Store ctx × (classicalOracles.HiddenState × (History × (switch input arms).Path)) →
      Store ctx × (classicalOracles.HiddenState ×
        (History × ((index : Fin dimension) × (arms index).Path))) :=
    fun record => (record.1, (record.2.1, (record.2.2.1, paths record.2.2.2)))
  let encode : Store ctx × (classicalOracles.HiddenState ×
      (History × ((index : Fin dimension) × (arms index).Path))) →
        Store ctx × (classicalOracles.HiddenState × (History × (switch input arms).Path)) :=
    fun record => (record.1, (record.2.1, (record.2.2.1, paths.symm record.2.2.2)))
  have restored : (executed.mapClassical decode).mapClassical encode = executed := by
    rw [ExecutionState.executionState_mapClassical_comp]
    have inverse : encode ∘ decode = (fun record => record) := by
      funext record
      simp only [encode, decode, Function.comp_def, Equiv.symm_apply_apply]
    exact (ExecutionState.executionState_mapClassical_congr
      (first := Classical.decEq _) (second := Classical.decEq _) executed inverse).trans
      (ExecutionState.mapClassical_id executed)
  have actual := switch_execute_fixed_selector
    (model := .quantum gates oracles operations classicalOracles) (pre := ctx) (post := ctx)
    input arms environment Reference value state fixed
  have pushed := congrArg (fun result => result.mapClassical encode) actual
  change (executed.mapClassical decode).mapClassical encode = _ at pushed
  rw [restored] at pushed
  dsimp only [arms] at pushed
  rw [execute_unitary] at pushed
  simp only [ExecutionState.executionState_mapClassical_comp, Function.comp_def] at pushed
  exact pushed

/-- A tag copied from the original read exposes each fixed selector without changing the state. -/
private lemma finiteSelectedUnitary_execute_tagged
    (input : CInputRef ctx (.finite dimension))
    (program : Fin dimension → UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations classicalOracles).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (classicalOracles.HiddenState × (History × Fin dimension)))
    (accurate : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read input).toFin = entry.2.2.2) :
    (finiteSelectedUnitary (allowAllocation := allowAllocation) input program).execute
      environment Reference state =
      @ExecutionState.mapClassical _ _ _ _ (ctx.register.prod Reference) (Classical.decEq _)
        (state.applyUnitary fun entry => UnitaryOperator.prodTensor
          ((program entry.2.2.2).matrix environment.quantum) (1 : UnitaryOperator Reference))
        (fun entry => (entry.1, (entry.2.1, (entry.2.2,
          finiteSelectedPath (allowAllocation := allowAllocation)
            (operations := operations) (classicalOracles := classicalOracles)
            input program entry.2.2.2)))) := by
  let code := finiteSelectedUnitary (allowAllocation := allowAllocation)
    (operations := operations) (classicalOracles := classicalOracles) input program
  let path := finiteSelectedPath (allowAllocation := allowAllocation)
    (operations := operations) (classicalOracles := classicalOracles) input program
  let operator (value : Fin dimension) :=
    UnitaryOperator.prodTensor ((program value).matrix environment.quantum)
      (1 : UnitaryOperator Reference)
  let record (value : Fin dimension)
      (entry : Store ctx × (classicalOracles.HiddenState × (History × Fin dimension))) :
      Store ctx × (classicalOracles.HiddenState × ((History × Fin dimension) × code.Path)) :=
    (entry.1, (entry.2.1, (entry.2.2, path value)))
  let mapped : State ctx Reference
      (classicalOracles.HiddenState × ((History × Fin dimension) × code.Path)) :=
    (state.applyUnitary (fun entry => operator entry.2.2.2)).mapClassical
      (fun entry => record entry.2.2.2 entry)
  change code.execute environment Reference state = mapped
  have fibers (value : Fin dimension) :
      (code.execute environment Reference state).selectHistory
        (fun entry => entry.2.1.2) value =
      mapped.selectHistory (fun entry => entry.2.1.2) value := by
    let part := state.selectHistory (fun entry => entry.2.2) value
    have partTag (entry) (positive : 0 < (part.block entry).mass) : entry.2.2.2 = value := by
      by_contra different
      change 0 < ((state.selectClassical (fun entry => entry.2.2.2) value).block entry).mass
        at positive
      rw [ExecutionState.selectClassical_block, ite_eq_right different,
        DensityOperator.zero_mass] at positive
      exact (lt_irrefl _ positive).elim
    have fixed (entry) (positive : 0 < (part.block entry).mass) :
        (entry.1.read input).toFin = value := by
      have originalPositive : 0 < (state.block entry).mass := by
        simpa only [part, State.selectHistory, ExecutionState.selectClassical_block,
          ite_eq_left (partTag entry positive)] using positive
      exact (accurate entry originalPositive).trans (partTag entry positive)
    rw [execute_selectHistory code environment Reference state Prod.snd value]
    change code.execute environment Reference part =
      mapped.selectClassical (fun entry => entry.2.2.1.2) value
    unfold mapped
    rw [ExecutionState.mapClassical_selectClassical,
      ExecutionState.selectClassical_applyUnitary]
    change code.execute environment Reference part =
      (part.applyUnitary (fun entry => operator entry.2.2.2)).mapClassical
        (fun entry => record entry.2.2.2 entry)
    have executes := finiteSelectedUnitary_execute_fixed (allowAllocation := allowAllocation)
      input program environment part value fixed
    change code.execute environment Reference part = _ at executes
    rw [executes]
    have operators := ExecutionState.applyUnitary_congr_on_positive part
      (fun entry => operator entry.2.2.2) (fun _ => operator value)
      (fun entry positive => congrArg operator (partTag entry positive))
    rw [operators]
    apply ExecutionState.mapClassical_congr_on_positive
    intro entry positive
    have original : 0 < (part.block entry).mass := by
      simpa only [ExecutionState.applyUnitary_block, DensityOperator.applyUnitary_mass]
        using positive
    rw [partTag entry original]
  apply ExecutionState.ext
  intro result
  have actual := congrArg (fun output => output.block result) (fibers result.2.2.1.2)
  simpa only [State.selectHistory, ExecutionState.selectClassical_block, ite_true] using actual

/-- Exact execution retains every store, service, prior history and reference block. -/
public lemma finiteSelectedUnitary_execute (input : CInputRef ctx (.finite dimension))
    (program : Fin dimension → UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations classicalOracles).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (classicalOracles.HiddenState × History)) :
    (finiteSelectedUnitary (allowAllocation := allowAllocation) input program).execute
      environment Reference state =
      @ExecutionState.mapClassical _ _ _ _ (ctx.register.prod Reference) (Classical.decEq _)
        (state.applyUnitary fun entry => UnitaryOperator.prodTensor
          ((program (entry.1.read input).toFin).matrix environment.quantum)
            (1 : UnitaryOperator Reference))
        (fun entry => (entry.1, (entry.2.1, (entry.2.2,
          finiteSelectedPath (allowAllocation := allowAllocation)
            (operations := operations) (classicalOracles := classicalOracles)
            input program (entry.1.read input).toFin)))) := by
  let code := finiteSelectedUnitary (allowAllocation := allowAllocation)
    (operations := operations) (classicalOracles := classicalOracles) input program
  let tag (entry : Store ctx × (classicalOracles.HiddenState × History)) :
      Store ctx × (classicalOracles.HiddenState × (History × Fin dimension)) :=
    (entry.1, (entry.2.1, (entry.2.2, (entry.1.read input).toFin)))
  let tagged : State ctx Reference
      (classicalOracles.HiddenState × (History × Fin dimension)) := state.mapClassical tag
  have accurate (entry) (positive : 0 < (tagged.block entry).mass) :
      (entry.1.read input).toFin = entry.2.2.2 := by
    obtain ⟨_, fromOriginal, _⟩ :=
      (ExecutionState.mapClassical_block_mass_pos_iff state tag entry).mp positive
    subst entry
    rfl
  have untagged : tagged.mapHistory (fun entry => (entry.1, entry.2.1)) = state := by
    dsimp only [tagged, State.mapHistory]
    rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
    exact ExecutionState.mapClassical_id state
  have erased := congrArg
    (fun output : State ctx Reference (classicalOracles.HiddenState ×
        ((History × Fin dimension) × code.Path)) =>
      output.mapHistory (fun record => (record.1, (record.2.1.1, record.2.2))))
    (finiteSelectedUnitary_execute_tagged (allowAllocation := allowAllocation)
      input program environment tagged accurate)
  have pushOperator : (tagged.applyUnitary fun entry => UnitaryOperator.prodTensor
      ((program entry.2.2.2).matrix environment.quantum) (1 : UnitaryOperator Reference)) =
    (state.applyUnitary fun entry => UnitaryOperator.prodTensor
      ((program (entry.1.read input).toFin).matrix environment.quantum)
      (1 : UnitaryOperator Reference)).mapClassical tag := by
    exact ExecutionState.applyUnitary_mapClassical_instances state tag _
  have runUntagged : code.execute environment Reference state =
      (code.execute environment Reference tagged).mapHistory
        (fun record => (record.1, (record.2.1.1, record.2.2))) :=
    (congrArg (code.execute environment Reference) untagged).symm.trans
      (execute_mapHistory code environment Reference tagged Prod.fst)
  refine runUntagged.trans ?_
  rw [pushOperator] at erased
  dsimp only [State.mapHistory] at erased
  rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance),
    ExecutionState.executionState_mapClassical_comp_instances (result := Classical.decEq _)]
    at erased
  exact erased

/-- Forgetting only the complete execution record preserves each selected reference block. -/
public lemma finiteSelectedUnitary_quantumMarginal (input : CInputRef ctx (.finite dimension))
    (program : Fin dimension → UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations classicalOracles).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (classicalOracles.HiddenState × History)) :
    ((finiteSelectedUnitary (allowAllocation := allowAllocation) input program).execute
      environment Reference state).quantumMarginal =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((program (entry.1.read input).toFin).matrix environment.quantum)
          (1 : UnitaryOperator Reference)).quantumMarginal := by
  rw [finiteSelectedUnitary_execute, ExecutionState.mapClassical_quantumMarginal]

/-- One complete actual store selects one exact unitary on its full reference-correlated block. -/
lemma finiteSelectedUnitary_store_matrix (input : CInputRef ctx (.finite dimension))
    (program : Fin dimension → UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations classicalOracles).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (classicalOracles.HiddenState × History))
    (original : Store ctx) :
    (ExecutionState.filterClassical
      ((finiteSelectedUnitary (allowAllocation := allowAllocation)
        (operations := operations) (classicalOracles := classicalOracles) input program).execute
        environment Reference state) (fun entry => entry.1 = original)).quantumMarginal.matrix =
      (DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor
          ((program (original.read input).toFin).matrix environment.quantum)
          (1 : UnitaryOperator Reference))
        (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal).matrix := by
  let code := finiteSelectedUnitary (allowAllocation := allowAllocation)
    (operations := operations) (classicalOracles := classicalOracles) input program
  let update : Store ctx × (classicalOracles.HiddenState × History) →
      Store ctx × (classicalOracles.HiddenState × (History × code.Path)) :=
    fun entry => (entry.1, (entry.2.1, (entry.2.2,
      finiteSelectedPath (allowAllocation := allowAllocation)
      (operations := operations) (classicalOracles := classicalOracles)
      input program (entry.1.read input).toFin)))
  let acted := state.applyUnitary fun entry => UnitaryOperator.prodTensor
    ((program (entry.1.read input).toFin).matrix environment.quantum)
      (1 : UnitaryOperator Reference)
  have executed := congrArg
    (fun result : State ctx Reference
        (classicalOracles.HiddenState × (History × code.Path)) =>
      ((result.mapClassical (fun entry => entry.1)).block original).matrix)
    (finiteSelectedUnitary_execute (allowAllocation := allowAllocation)
      input program environment state)
  have composition := congrArg
    (fun result : ExecutionState (Store ctx) (Register.prod ctx.register Reference) =>
      (result.block original).matrix)
    (ExecutionState.executionState_mapClassical_comp acted update (fun entry => entry.1))
  refine (BasisSeeded.store_matrix (code.execute environment Reference state) original).symm.trans
    (executed.trans (composition.trans ?_))
  let part := state.filterClassical (fun entry => entry.1 = original)
  let chosen := UnitaryOperator.prodTensor
    ((program (original.read input).toFin).matrix environment.quantum)
    (1 : UnitaryOperator Reference)
  have fixed :
      (∑ entry : Store ctx × (classicalOracles.HiddenState × History),
        if entry.1 = original then (acted.block entry).matrix else 0) =
        ∑ entry : Store ctx × (classicalOracles.HiddenState × History),
          (DensityOperator.applyUnitary chosen (part.block entry)).matrix := by
    apply Finset.sum_congr rfl
    intro entry _
    by_cases same : entry.1 = original
    · simp only [acted, ExecutionState.applyUnitary_block, part,
        ExecutionState.filterClassical_block, same, ite_true, chosen]
    · simp only [part, ExecutionState.filterClassical_block, same, ite_false,
        DensityOperator.applyUnitary_matrix, DensityOperator.zero_matrix,
        Matrix.mul_zero, Matrix.zero_mul]
  exact fixed.trans (congrArg DensityOperator.matrix
    (ExecutionState.fixedUnitary_quantumMarginal part chosen))


end

end QuantumAlg.Circuit
