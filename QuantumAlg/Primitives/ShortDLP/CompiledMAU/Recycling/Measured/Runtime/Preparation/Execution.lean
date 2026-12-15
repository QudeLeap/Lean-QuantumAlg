/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Reference
import all QuantumAlg.Core.Algorithm.ExecutionState.Unitary
import all QuantumAlg.Core.Base.Gate.BasisAction
import all QuantumAlg.Core.Execution.Basis.Seeded.Unitary
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Classical.Workspace.Prefix
import all QuantumAlg.Core.Execution.Classical.Workspace.Prefix.Embedding
import all QuantumAlg.Core.Execution.Classical.Workspace.Record.Unitary
import all QuantumAlg.Core.Execution.Context.Embedding.Union
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Context.Permutation.References
import all QuantumAlg.Core.Execution.Context.Relabeling.References
import all QuantumAlg.Core.Execution.Context.Union.References
import all QuantumAlg.Core.Execution.Instrument.WorkspacePrefix
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Measurement.Cells.Frame
import all QuantumAlg.Core.Execution.Measurement.Cells.Store.Observation
import all QuantumAlg.Core.Execution.Preparation.Laws
import all QuantumAlg.Core.Execution.Preparation.Observation
import all QuantumAlg.Core.Execution.Reference.Observation
import all QuantumAlg.Core.Execution.Reference.Preparation
import all QuantumAlg.Core.Execution.Reference.Weighted
import all QuantumAlg.Core.Execution.State.Support
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Execution
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Storage.Finite
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Execution
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Record
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Construction
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation.Observation
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation.Seed
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.EncodedPower
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Execution
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Program
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Record
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Execution
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Record
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Stage.Components
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Stage.Tail

/-! # Actual runtime preparation execution -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation
noncomputable section
open scoped BigOperators
open Execution ClassicalWorkspace
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open NormalizedVector EncodedBit.MeasuredUncompute
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Exponentiation.Gidney.Measured.Runtime
attribute [local instance] Classical.decEq

/-- The true bit push and pop preserve every reference block and append the real native path. -/
lemma seedNested_execute {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (SeedOneCtx ctx width) Reference (Model.HiddenState × History)) :
    (seedNested width sameWires modulus).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (seedBodyAction (ctx := ctx) width sameWires modulus environment
          (entry.1.pushWorkspace (SeedOneCtx ctx width).canonicalFreshKey .bit
            (SeedOneCtx ctx width).canonicalFreshKey_fresh))
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          let result := seedInnerRecord width sameWires modulus entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2))) := by
  have actual := Circuit.execute_workspaceStoreUnitaryRecord environment
    (SeedOneCtx ctx width).canonicalFreshKey .bit (SeedOneCtx ctx width).canonicalFreshKey_fresh
    (seedBody width sameWires modulus) (seedBodyRecord width sameWires modulus)
    (seedBodyAction (ctx := ctx) width sameWires modulus environment)
    (fun Reference {History} _ state =>
      seedBody_execute (ctx := ctx) width sameWires modulus environment Reference state)
    Reference state
  exact actual

/-- Both original scopes return their actual Store and retain all hidden history and reference. -/
lemma seedScopes_execute {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History)) :
    (seedScopes width sameWires modulus).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (seedBodyAction (ctx := ctx) width sameWires modulus environment
          (seedEntered width entry.1))
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          let result := seedOuterRecord width sameWires modulus entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2))) := by
  have actual := Circuit.execute_workspaceStoreUnitaryRecord environment
    ctx.canonicalFreshKey (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh
    (seedNested width sameWires modulus) (seedInnerRecord width sameWires modulus)
    (fun store => seedBodyAction (ctx := ctx) width sameWires modulus environment
      (store.pushWorkspace (SeedOneCtx ctx width).canonicalFreshKey .bit
        (SeedOneCtx ctx width).canonicalFreshKey_fresh))
    (fun Reference {History} _ state =>
      seedNested_execute (ctx := ctx) width sameWires modulus environment Reference state)
    Reference state
  exact actual

/-- The actual fresh native comparison chooses the unitary from the original modulus read. -/
lemma seedScopeAction_selected {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (store : Store ctx) :
    seedBodyAction (ctx := ctx) width sameWires modulus environment (seedEntered width store) =
      if (store.read modulus).toNat = 1 then (1 : UnitaryOperator ctx.register) else
        (unitaryOfEqualWires (Physical.qubits width).toQuantum ctx.quantumLayout sameWires
          (seedSource width)).matrix environment.quantum := by
  unfold seedBodyAction
  rw [seedFlag_value]
  by_cases one : (store.read modulus).toNat = 1
  · simp only [seedArm, CShape.Value.toBool, one, decide_true, ite_true,
      UnitaryCircuit.identity_matrix]
    ext row column
    exact Execution.ite_decisions _ _ _ _
  · simp only [seedArm, CShape.Value.toBool, one, decide_false, Bool.false_eq_true, ite_false]
    rfl

/-- Popping the actual returned private cells preserves the complete original store. -/
lemma seedOuterRecord_store {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx) :
    (seedOuterRecord width sameWires modulus store).1 = store := rfl

/-- The full executed scopes preserve Store and select their real gate using the original read. -/
lemma seedScopes_execute_selected {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History)) :
    (seedScopes width sameWires modulus).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (if (entry.1.read modulus).toNat = 1 then (1 : UnitaryOperator ctx.register) else
          (unitaryOfEqualWires (Physical.qubits width).toQuantum ctx.quantumLayout sameWires
            (seedSource width)).matrix environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          (entry.1, (entry.2.1, (entry.2.2,
            (seedOuterRecord width sameWires modulus entry.1).2))) := by
  have actual := seedScopes_execute width sameWires modulus environment Reference state
  have operators :
      (fun entry : Store ctx × (Model.HiddenState × History) => UnitaryOperator.prodTensor
        (seedBodyAction (ctx := ctx) width sameWires modulus environment
          (seedEntered width entry.1))
        (1 : UnitaryOperator Reference)) =
      (fun entry : Store ctx × (Model.HiddenState × History) => UnitaryOperator.prodTensor
        (if (entry.1.read modulus).toNat = 1 then (1 : UnitaryOperator ctx.register) else
          (unitaryOfEqualWires (Physical.qubits width).toQuantum ctx.quantumLayout sameWires
            (seedSource width)).matrix environment.quantum)
        (1 : UnitaryOperator Reference)) := by
    funext entry
    exact congrArg (fun operator : UnitaryOperator ctx.register =>
      UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference))
      (seedScopeAction_selected width sameWires modulus environment entry.1)
  have applied := congrArg (fun selection => state.applyUnitary selection) operators
  have mapped := congrArg (fun part : State ctx Reference (Model.HiddenState × History) =>
    part.mapClassical fun entry =>
      let result := seedOuterRecord width sameWires modulus entry.1
      (result.1, (entry.2.1, (entry.2.2, result.2)))) applied
  have complete := actual.trans mapped
  exact complete.trans (ExecutionState.executionState_mapClassical_congr _ (by
    funext entry
    rfl))

/-- The real allocation supplies the full zero quantum frame internally for every original input. -/
lemma runtimeAllocate_zero (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
    (m ell width : Nat) (environment : Model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State caller Reference (Model.HiddenState × History)) :
    BasisSeeded.Holds (Stage.StageCtx caller noQuantum m ell width).quantumLayout.zeroLabel
      ((runtimeAllocate caller noQuantum m ell width).execute environment Reference state) := by
  let allocated : Circuit Model caller (bankContext caller noQuantum width) :=
    .prepareZero (gates := AlgorithmGate.model) (oracles := .empty)
      (operations := BitWord.model) (classicalOracles := .empty) caller caller.canonicalFreshKey
      (Physical.qubits width).toQuantum
      caller.runtimeCtx_canonicalFreshKey_fresh
      (ShortDLP.CompiledMAU.Recycling.Measured.preparationDisjoint caller noQuantum width)
  let retained := MeasurementCells.allocate (model := Model) (bankContext caller noQuantum width)
    2 (resultBits m ell + (width - 2))
  have bankZero : BasisSeeded.Holds (bankContext caller noQuantum width).quantumLayout.zeroLabel
      (allocated.execute environment Reference state) := by
    have actual := Circuit.prepareZero_empty_seeded (environment := environment)
      (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
      (services := .empty) caller.canonicalFreshKey (Physical.qubits width).toQuantum
      caller.runtimeCtx_canonicalFreshKey_fresh
      (ShortDLP.CompiledMAU.Recycling.Measured.preparationDisjoint caller noQuantum width)
      (ShortDLP.CompiledMAU.Recycling.Measured.empty_systemCount caller noQuantum) state
    rw [ShortDLP.CompiledMAU.Recycling.Measured.allocated_zero caller noQuantum width] at actual
    exact actual
  have actual := MeasurementCells.allocate_seeded (environment := environment) (model := Model)
    (bankContext caller noQuantum width) 2 (resultBits m ell + (width - 2))
    (bankContext caller noQuantum width).quantumLayout.zeroLabel
    (allocated.execute environment Reference state) bankZero
  rw [ShortDLP.CompiledMAU.Recycling.Measured.retained_zero caller noQuantum m ell width] at actual
  exact BasisSeeded.seq (environment := environment) allocated retained
    (Stage.StageCtx caller noQuantum m ell width).quantumLayout.zeroLabel state actual

/-- A real retained-cell push preserves any domain of an earlier actual structural input read. -/
lemma runtime_retain_read_supported {ctx : RuntimeCtx .quantum} {observed : CShape}
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (input : CInputRef ctx observed) (allowed : observed.Value → Prop)
    (environment : Model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History))
    (source : ∀ entry, 0 < (state.block entry).mass → allowed (entry.1.read input))
    (result : Store (ctx.addRetained key shape fresh) ×
      (Model.HiddenState × (History × Unit)))
    (positive : 0 < (((Circuit.retain (model := Model) ctx key shape fresh).execute
      environment Reference state).block result).mass) :
    allowed (result.1.read (input.underRetained key shape fresh)) := by
  have complete := Circuit.execute_retain (model := Model) (environment := environment)
    (Reference := Reference) state key shape fresh
  have mappedPositive := (congrArg (fun part :
      State (ctx.addRetained key shape fresh) Reference
        (Model.HiddenState × (History × Unit)) =>
        0 < (part.block result).mass) complete).mp positive
  obtain ⟨original, same, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state
      (fun entry => (entry.1.pushRetained key shape fresh, (entry.2.1, (entry.2.2, ()))))
      result).mp mappedPositive
  have read := Store.read_pushRetained_underRetained original.1 key shape fresh input
  have pushed := (congrArg allowed read).mpr (source original supported)
  have returned := congrArg Prod.fst same
  exact (congrArg (fun store : Store (ctx.addRetained key shape fresh) =>
    allowed (store.read (input.underRetained key shape fresh))) returned).mp pushed

/-- The original retained-cell recursion transports actual input-read support at every count. -/
lemma runtime_cells_read_supported {ctx : RuntimeCtx .quantum} {observed : CShape}
    (dimension : ℕ+) (count : Nat) (input : CInputRef ctx observed)
    (allowed : observed.Value → Prop) (environment : Model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History))
    (source : ∀ entry, 0 < (state.block entry).mass → allowed (entry.1.read input)) :
    ∀ result, 0 < (((MeasurementCells.allocate (model := Model) ctx dimension count).execute
      environment Reference state).block result).mass →
      allowed (result.1.read (MeasurementCells.liftInput dimension input count)) := by
  induction count with
  | zero =>
      intro result positive
      rcases result with ⟨store, hidden, history, path⟩
      cases path
      have complete := Circuit.execute_id_block (model := Model) (allowAllocation := true)
        (environment := environment) (Reference := Reference) state store hidden history
      have supported := (congrArg (fun density => 0 < density.mass) complete).mp positive
      exact source (store, (hidden, history)) supported
  | succ count ih =>
      intro result positive
      let first := MeasurementCells.allocate (model := Model) ctx dimension count
      let middle := MeasurementCells.context ctx dimension count
      let second := Circuit.retain (model := Model) middle middle.canonicalFreshKey
        (.finite dimension) middle.canonicalFreshKey_fresh
      have retainedSupported := runtime_retain_read_supported middle.canonicalFreshKey
        (.finite dimension) middle.canonicalFreshKey_fresh
        (MeasurementCells.liftInput dimension input count) allowed environment Reference
        (first.execute environment Reference state) (fun entry supported => ih entry supported)
      have complete := Circuit.execute_seq (model := Model) (environment := environment)
        (Reference := Reference) first second state
      have transported := (congrArg (fun part :
          State (MeasurementCells.context ctx dimension (count + 1)) Reference
            (Model.HiddenState × (History × (first.Path × Unit))) =>
          0 < (part.block result).mass) complete).mp positive
      have afterRetain : ∀ entry,
          0 < ((second.execute environment Reference
            (first.execute environment Reference state)).block entry).mass →
          allowed (entry.1.read (MeasurementCells.liftInput dimension input (count + 1))) :=
        fun entry supported => retainedSupported entry supported
      exact State.supported_store_mapHistory
        (second.execute environment Reference (first.execute environment Reference state))
        (fun history => (history.1, (history.2.1.1, (history.2.1.2, history.2.2))))
        (fun store => allowed (store.read (MeasurementCells.liftInput dimension input (count + 1))))
        afterRetain result transported

/-- Real owned zero preparation preserves the supported domain of every original input read. -/
lemma runtime_prepareZero_read_supported {ctx : RuntimeCtx .quantum} {observed : CShape}
    {count : Nat} (key : StorageKey) (layout : QuantumLayout count) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx)
    (input : CInputRef ctx observed) (allowed : observed.Value → Prop)
    (environment : Model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History))
    (source : ∀ entry, 0 < (state.block entry).mass → allowed (entry.1.read input))
    (result : Store (ctx.addOwnedLayout key layout fresh disjoint) ×
      (Model.HiddenState × (History × Unit)))
    (positive : 0 < (((Circuit.prepareZero (gates := AlgorithmGate.model) (oracles := .empty)
      (operations := BitWord.model) (classicalOracles := .empty)
        ctx key layout fresh disjoint).execute
        environment Reference state).block result).mass) :
    allowed (result.1.read (input.underOwnedLayout key layout fresh disjoint)) := by
  rw [Circuit.execute_prepareZero] at positive
  dsimp only [State.prepare, State.mapHistory] at positive
  rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
    at positive
  obtain ⟨original, same, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ result).mp positive
  have sourcePositive : 0 < (state.block original).mass :=
    lt_of_lt_of_eq supported
      (prepareContext_block_mass state key layout fresh disjoint
        (BasisPreparation.zero layout).normalized original)
  have read := Store.read_pushOwnedLayout_underOwnedLayout original.1 key layout fresh
    disjoint input
  have pushed := (congrArg allowed read).mpr (source original sourcePositive)
  have returned := congrArg Prod.fst same
  exact (congrArg (fun store : Store (ctx.addOwnedLayout key layout fresh disjoint) =>
    allowed (store.read (input.underOwnedLayout key layout fresh disjoint))) returned).mp pushed

/-- Original input-read domains survive the actual full bank/output/vent allocation internally. -/
lemma runtimeAllocate_read_supported (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width : Nat) {observed : CShape}
    (input : CInputRef caller observed) (allowed : observed.Value → Prop)
    (environment : Model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference (Model.HiddenState × History))
    (source : ∀ entry, 0 < (state.block entry).mass → allowed (entry.1.read input)) :
    ∀ result, 0 < (((runtimeAllocate caller noQuantum m ell width).execute
      environment Reference state).block result).mass →
      allowed (result.1.read
        (PreparationObservation.preparedInput caller noQuantum m ell width input)) := by
  let first : Circuit Model caller (bankContext caller noQuantum width) :=
    Circuit.prepareZero (gates := AlgorithmGate.model) (oracles := .empty)
      (operations := BitWord.model) (classicalOracles := .empty) caller caller.canonicalFreshKey
      (Physical.qubits width).toQuantum caller.runtimeCtx_canonicalFreshKey_fresh
      (ShortDLP.CompiledMAU.Recycling.Measured.preparationDisjoint caller noQuantum width)
  let second := MeasurementCells.allocate (model := Model) (bankContext caller noQuantum width)
    2 (resultBits m ell + (width - 2))
  have bankSupported := runtime_prepareZero_read_supported caller.canonicalFreshKey
    (Physical.qubits width).toQuantum caller.runtimeCtx_canonicalFreshKey_fresh
    (ShortDLP.CompiledMAU.Recycling.Measured.preparationDisjoint caller noQuantum width)
    input allowed environment Reference state source
  have cellsSupported := runtime_cells_read_supported 2 (resultBits m ell + (width - 2))
    (input.underOwnedLayout caller.canonicalFreshKey (Physical.qubits width).toQuantum
      caller.runtimeCtx_canonicalFreshKey_fresh
      (ShortDLP.CompiledMAU.Recycling.Measured.preparationDisjoint caller noQuantum width))
    allowed environment Reference (first.execute environment Reference state)
    (fun entry supported => bankSupported entry supported)
  intro result positive
  have complete := Circuit.execute_seq (model := Model) (environment := environment)
    (Reference := Reference) first second state
  have transported := (congrArg (fun part : State
      (Stage.StageCtx caller noQuantum m ell width) Reference
      (Model.HiddenState × (History × (first.Path × second.Path))) =>
        0 < (part.block result).mass) complete).mp positive
  have afterCells : ∀ entry,
      0 < ((second.execute environment Reference
        (first.execute environment Reference state)).block entry).mass →
      allowed (entry.1.read
        (PreparationObservation.preparedInput caller noQuantum m ell width input)) :=
    fun entry supported => cellsSupported entry supported
  exact State.supported_store_mapHistory
    (second.execute environment Reference (first.execute environment Reference state))
    (fun history => (history.1, (history.2.1.1, (history.2.1.2, history.2.2))))
    (fun store => allowed (store.read
      (PreparationObservation.preparedInput caller noQuantum m ell width input)))
    afterCells result transported

/-- The full actual scopes preserve every complete-store weighted reference entry. -/
lemma seedScopes_reference_store {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History))
    (weight : Store ctx → Complex) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((seedScopes width sameWires modulus).execute environment Reference state)
      (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum state (fun entry _ => weight entry.1) left right := by
  let selected := fun entry : Store ctx × (Model.HiddenState × History) =>
    if (entry.1.read modulus).toNat = 1 then (1 : UnitaryOperator ctx.register) else
      (unitaryOfEqualWires (Physical.qubits width).toQuantum ctx.quantumLayout sameWires
        (seedSource width)).matrix environment.quantum
  let changed : State ctx Reference (Model.HiddenState × History) :=
    state.applyUnitary fun entry => UnitaryOperator.prodTensor (selected entry)
      (1 : UnitaryOperator Reference)
  let update := fun entry : Store ctx × (Model.HiddenState × History) =>
    (entry.1, (entry.2.1, (entry.2.2, (seedOuterRecord width sameWires modulus entry.1).2)))
  have actual := seedScopes_execute_selected width sameWires modulus environment Reference state
  have aligned : (seedScopes width sameWires modulus).execute environment Reference state =
      changed.mapClassical update :=
    actual.trans (ExecutionState.executionState_mapClassical_congr _ rfl)
  have executed := congrArg (fun output : State ctx Reference
      (Model.HiddenState × (History × (seedScopes width sameWires modulus).Path)) =>
    ExecutionState.referenceFiberSum output (fun entry _ => weight entry.1) left right) aligned
  have preserved := ExecutionState.referenceFiberSum_applyLocalUnitary state selected
    (fun entry => weight entry.1) left right
  exact executed.trans ((ExecutionState.referenceFiberSum_mapClassical changed update
    (fun entry _ => weight entry.1) left right).trans preserved)

/-- Width zero adds identity history; positive widths keep the actual local unitary. -/
lemma seedProgram_reference_store {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History))
    (weight : Store ctx → Complex) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((seedProgram width sameWires modulus).execute environment Reference state)
      (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum state (fun entry _ => weight entry.1) left right := by
  cases width with
  | zero =>
      have actual := Circuit.execute_id (model := Model) (allowAllocation := true)
        (environment := environment) (Reference := Reference) state
      have executed := congrArg (fun output : State ctx Reference
          (Model.HiddenState × (History × Unit)) =>
        ExecutionState.referenceFiberSum output (fun entry _ => weight entry.1) left right) actual
      exact executed.trans (ExecutionState.referenceFiberSum_mapClassical state
        (fun entry => (entry.1, (entry.2.1, (entry.2.2, ()))))
        (fun entry _ => weight entry.1) left right)
  | succ w =>
      exact seedScopes_reference_store (w + 1) sameWires modulus
        environment Reference state weight left right

/-- Actual quantum and retained allocation preserves original complete store-reference fibers. -/
lemma runtimeAllocate_reference_store (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width : Nat)
    (environment : Model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference (Model.HiddenState × History))
    (weight : Store (Stage.StageCtx caller noQuantum m ell width) → Complex)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((runtimeAllocate caller noQuantum m ell width).execute environment Reference state)
      (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => weight
          (PreparationObservation.preparedStore caller noQuantum m ell width entry.1))
        left right := by
  let first : Circuit Model caller (bankContext caller noQuantum width) :=
    Circuit.prepareZero (gates := AlgorithmGate.model) (oracles := .empty)
      (operations := BitWord.model) (classicalOracles := .empty) caller caller.canonicalFreshKey
      (Physical.qubits width).toQuantum caller.runtimeCtx_canonicalFreshKey_fresh
      (ShortDLP.CompiledMAU.Recycling.Measured.preparationDisjoint caller noQuantum width)
  let second := MeasurementCells.allocate (model := Model) (bankContext caller noQuantum width)
    2 (resultBits m ell + (width - 2))
  have complete := Circuit.referenceFiberSum_execute_seq (environment := environment)
    first second state weight left right
  have cells := MeasurementCells.allocate_referenceFiberSum_store (environment := environment)
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (classicalOracles := .empty) (bankContext caller noQuantum width) 2
    (resultBits m ell + (width - 2)) (first.execute environment Reference state) weight left right
  have bank := Circuit.referenceFiberSum_execute_prepareZero (environment := environment)
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (classicalOracles := .empty) (ctx := caller) caller.canonicalFreshKey
    (Physical.qubits width).toQuantum caller.runtimeCtx_canonicalFreshKey_fresh
    (ShortDLP.CompiledMAU.Recycling.Measured.preparationDisjoint caller noQuantum width)
    state (fun stored => weight (MeasurementCells.pushStore 2
      (resultBits m ell + (width - 2)) stored)) left right
  exact complete.trans (cells.trans bank)

/-- The source-only runtime preparation keeps every original store-reference coefficient. -/
lemma runtimePrepare_reference_store (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width : Nat)
    (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (environment : Model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference (Model.HiddenState × History))
    (weight : Store (Stage.StageCtx caller noQuantum m ell width) → Complex)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((runtimePrepare caller noQuantum m ell width modulus).execute environment Reference state)
      (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => weight
          (PreparationObservation.preparedStore caller noQuantum m ell width entry.1))
        left right := by
  let first := runtimeAllocate caller noQuantum m ell width
  let second := seedProgram width (context_wires caller noQuantum m ell width)
    (PreparationObservation.preparedInput caller noQuantum m ell width modulus)
  have complete := Circuit.referenceFiberSum_execute_seq (environment := environment)
    first second state weight left right
  have seeded := seedProgram_reference_store width (context_wires caller noQuantum m ell width)
    (PreparationObservation.preparedInput caller noQuantum m ell width modulus)
    environment Reference (first.execute environment Reference state) weight left right
  have allocated := runtimeAllocate_reference_store caller noQuantum m ell width
    environment Reference state weight left right
  exact complete.trans (seeded.trans allocated)

end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation
