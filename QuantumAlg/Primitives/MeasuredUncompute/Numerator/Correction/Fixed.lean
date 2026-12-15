/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Reflection.Resources
import all QuantumAlg.Components.Encoded.BitGates.Word.PhaseCorrection.Stored.Resources
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Store
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Primitives.MAU.Multiplication.VariableGidney.Resources
import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Runtime
import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Values
import all QuantumAlg.Primitives.MeasuredUncompute.ReusedProduct

/-! # Fixed numerator recomputation, retained phase reads, and exact inverse -/

namespace QuantumAlg.MeasuredUncompute.NumeratorCorrection.Fixed

noncomputable section

open Execution MAU.Inversion.SharedEEA MAU.Multiplication EncodedBit.Word ProductPlacement

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

private abbrev Model := ExecutionModel.quantum AlgorithmGate.model .empty
private abbrev Ctx := NumeratorMeasurement.context
private abbrev Code (width : Nat) := Circuit Model (Ctx width) (Ctx width)
private abbrev Word (width : Nat) :=
  UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (frameEncoding width).width).toQuantum

private def phaseGate (width : Nat) (index : Fin width) :
    Word width :=
  ((ReusedProduct.measuredWord width).bit index).pauliZ (QubitLayout.canonical _) .empty

private def phaseCode (width : Nat) : Code width :=
  PhaseCorrection.Stored.code (NumeratorMeasurement.input width)
    (fun index => NumeratorRuntime.program width (phaseGate width index)) (List.finRange width)

private def undo (width : Nat) (modulus : Fin (2 ^ width + 1)) :
    Word width :=
  (ReusedProduct.compute width modulus).dagger (AlgorithmGate.oracleFreeAdjoints .empty)

/-- Compute once, read each retained cell for its fixed Z arm, then run the literal inverse. -/
def code (width : Nat) (modulus : Fin (2 ^ width + 1)) : Code width :=
  (NumeratorRuntime.code width (ReusedProduct.compute width modulus)).seq
    ((phaseCode width).seq (NumeratorRuntime.code width (undo width modulus)))

private def phaseRecord (width : Nat) (store : Store (Ctx width)) : (phaseCode width).Path :=
  PhaseCorrection.Stored.record (NumeratorMeasurement.input width)
    (fun index => NumeratorRuntime.program width (phaseGate width index))
    (List.finRange width) store

/-- The complete chronology includes every retained finite read at its original position. -/
def record (width : Nat) (modulus : Fin (2 ^ width + 1)) (store : Store (Ctx width)) :
    (code width modulus).Path := ((), (phaseRecord width store, ()))

private lemma placed_operator (width : Nat)
    (word : Word width)
    (environment : OracleModel.empty.Interpretation) :
    (NumeratorRuntime.program width word).matrix environment =
      (word.binaryMatrix environment).reindex (NumeratorMeasurement.frameBasis width).symm := by
  apply Subtype.ext
  ext row column
  exact NumeratorRuntime.program_binary_matrix width word row column

private lemma placed_sequence (width : Nat)
    (first second : Word width)
    (environment : OracleModel.empty.Interpretation) :
    (NumeratorRuntime.program width (first.seq second)).matrix environment =
      (NumeratorRuntime.program width second).matrix environment *
        (NumeratorRuntime.program width first).matrix environment := by
  rw [placed_operator width (first.seq second) environment,
    placed_operator width first environment, placed_operator width second environment]
  exact (congrArg (UnitaryOperator.reindex (NumeratorMeasurement.frameBasis width).symm)
    (UnitaryCircuit.unitaryCircuit_binaryMatrix_seq first second environment)).trans
    (UnitaryOperator.unitaryOperator_reindex_mul _ _ _)

private lemma phase_operator (width : Nat) (mask : Fin width → Bool) (positions : List (Fin width))
    (environment : OracleModel.empty.Interpretation) :
    (PhaseCorrection.Stored.selected
      (fun index => NumeratorRuntime.program width (phaseGate width index)) mask
      positions).matrix environment =
    (NumeratorRuntime.program width (PhaseCorrection.sequence (QubitLayout.canonical _) .empty
      (ReusedProduct.measuredWord width) (positions.filter mask))).matrix environment := by
  induction positions with
  | nil =>
      let native : Word width := .identity AlgorithmGate.model .empty
        (QubitLayout.canonical (frameEncoding width).width).toQuantum
      change 1 = (NumeratorRuntime.program width native).matrix environment
      rw [placed_operator width native environment]
      have unit := UnitaryCircuit.unitaryCircuit_binaryMatrix_identity AlgorithmGate.model .empty
        (frameEncoding width).width environment
      exact ((congrArg (UnitaryOperator.reindex (NumeratorMeasurement.frameBasis width).symm)
        unit).trans (UnitaryOperator.unitaryOperator_reindex_one _)).symm
  | cons index rest ih =>
      cases active : mask index
      · simpa [PhaseCorrection.Stored.selected, active] using ih
      · simp only [PhaseCorrection.Stored.selected, ite_eq_left active,
          List.filter_cons_of_pos active, PhaseCorrection.sequence, UnitaryCircuit.seq_matrix]
        rw [ih]
        exact (placed_sequence width (phaseGate width index)
          (PhaseCorrection.sequence (QubitLayout.canonical _) .empty
            (ReusedProduct.measuredWord width) (rest.filter mask)) environment).symm

private abbrev Realizes {width : Nat} (body : Code width)
    (path : Store (Ctx width) → body.Path) (native : Store (Ctx width) → Word width)
    (environment : Model.Environment) :=
  ∀ (Reference : Register) {History : Type} [Fintype History]
    (state : State (Ctx width) Reference (Model.HiddenState × History)),
    Circuit.ExecutesStoreUnitaryRecord body (fun store => (store, path store))
      (fun store => (NumeratorRuntime.program width (native store)).matrix environment.quantum)
      environment Reference state

private lemma realizes_native {width : Nat} (native : Word width)
    (environment : Model.Environment) :
    Realizes (NumeratorRuntime.code width native) (fun _ => ()) (fun _ => native) environment := by
  intro Reference History _ state
  unfold Circuit.ExecutesStoreUnitaryRecord
  exact (Circuit.execute_unitary environment state (NumeratorRuntime.program width native)).trans
    (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _)

private lemma realizes_seq {width : Nat} {first second : Code width}
    {firstPath : Store (Ctx width) → first.Path} {secondPath : Store (Ctx width) → second.Path}
    {firstWord secondWord : Store (Ctx width) → Word width} {environment : Model.Environment}
    (head : Realizes first firstPath firstWord environment)
    (tail : Realizes second secondPath secondWord environment) :
    Realizes (first.seq second) (fun store => (firstPath store, secondPath store))
      (fun store => (firstWord store).seq (secondWord store)) environment := by
  intro Reference History _ state
  unfold Realizes at head tail
  unfold Circuit.ExecutesStoreUnitaryRecord at head tail ⊢
  let firstRecord (store : Store (Ctx width)) := (store, firstPath store)
  let secondRecord (store : Store (Ctx width)) := (store, secondPath store)
  have actual := Circuit.execute_sequenceStoreUnitaryRecord first second firstRecord secondRecord
    (fun store => (NumeratorRuntime.program width (firstWord store)).matrix environment.quantum)
    (fun store => (NumeratorRuntime.program width (secondWord store)).matrix environment.quantum)
    environment head tail Reference state
  refine actual.trans ?_
  let update (entry : Store (Ctx width) × (Model.HiddenState × History)) :=
    let result := Circuit.sequenceStoreRecord first second firstRecord secondRecord entry.1
    (result.1, (entry.2.1, (entry.2.2, result.2)))
  have operators := funext fun entry : Store (Ctx width) × (Model.HiddenState × History) =>
    congrArg (fun op => UnitaryOperator.prodTensor op (1 : UnitaryOperator Reference))
      (placed_sequence width (firstWord entry.1) (secondWord entry.1) environment.quantum).symm
  have changed := congrArg (fun op => (state.applyUnitary op).mapClassical update) operators
  refine (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _).trans
    (changed.trans ?_)
  exact ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _

private def phaseWord (width : Nat) (store : Store (Ctx width)) : Word width :=
  PhaseCorrection.program (QubitLayout.canonical _) .empty (ReusedProduct.measuredWord width)
    (QubitReadouts.mask (store.read (NumeratorMeasurement.input width)))

private lemma realizes_phase (width : Nat) (environment : Model.Environment) :
    Realizes (phaseCode width) (phaseRecord width) (phaseWord width) environment := by
  intro Reference History _ state
  unfold Circuit.ExecutesStoreUnitaryRecord
  have actual := PhaseCorrection.Stored.code_realizes (allowAllocation := true)
    (NumeratorMeasurement.input width)
    (fun index => NumeratorRuntime.program width (phaseGate width index))
    (List.finRange width) environment Reference state
  refine actual.trans ?_
  have operators := funext fun entry : Store (Ctx width) × (Model.HiddenState × History) =>
    congrArg (fun op => UnitaryOperator.prodTensor op (1 : UnitaryOperator Reference))
      (phase_operator width (QubitReadouts.mask
        (entry.1.read (NumeratorMeasurement.input width))) (List.finRange width)
        environment.quantum)
  let update (entry : Store (Ctx width) × (Model.HiddenState × History)) :=
    (entry.1, (entry.2.1, (entry.2.2, phaseRecord width entry.1)))
  have changed := congrArg (fun op => (state.applyUnitary op).mapClassical update) operators
  refine (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _).trans
    (changed.trans ?_)
  exact ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _

/-- The actual lexical sequence acts by the original selected product on every joint block. -/
lemma code_realizes (width : Nat) (modulus : Fin (2 ^ width + 1))
    (environment : Model.Environment) :
    Realizes (code width modulus) (record width modulus) (fun store =>
      ReusedProduct.correction width modulus
        (QubitReadouts.mask (store.read (NumeratorMeasurement.input width)))) environment :=
  realizes_seq (realizes_native (ReusedProduct.compute width modulus) environment)
    (realizes_seq (realizes_phase width environment)
      (realizes_native (undo width modulus) environment))

/-- Dropping the actual finite path keeps the exact native operation on every Reference. -/
lemma code_quantumMarginal (width : Nat) (modulus : Fin (2 ^ width + 1))
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State (Ctx width) Reference (Model.HiddenState × History)) :
    ((code width modulus).execute environment Reference state).quantumMarginal =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((NumeratorRuntime.program width (ReusedProduct.correction width modulus
          (QubitReadouts.mask (entry.1.read (NumeratorMeasurement.input width))))).matrix
            environment.quantum)
        (1 : UnitaryOperator Reference)).quantumMarginal := by
  have executed := code_realizes width modulus environment Reference state
  unfold Circuit.ExecutesStoreUnitaryRecord at executed
  exact (congrArg (fun output => output.quantumMarginal) executed).trans
    (ExecutionState.mapClassical_quantumMarginal _ _)

/-- Summing internal paths keeps the full output block at the same measured Store. -/
lemma store_matrix (width : Nat) (modulus : Fin (2 ^ width + 1))
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State (Ctx width) Reference (Model.HiddenState × History))
    (stored : Store (Ctx width)) :
    (((code width modulus).execute environment Reference state).filterClassical
      (fun entry => entry.1 = stored)).quantumMarginal.matrix =
      (DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor
          ((NumeratorRuntime.program width (ReusedProduct.correction width modulus
            (QubitReadouts.mask (stored.read (NumeratorMeasurement.input width))))).matrix
              environment.quantum)
          (1 : UnitaryOperator Reference))
        (state.filterClassical (fun entry => entry.1 = stored)).quantumMarginal).matrix :=
  Circuit.unitaryRecord_store_matrix (code width modulus) _ (record width modulus) environment
    state (code_realizes width modulus environment Reference state) stored

private abbrev phaseEvent : ResourcePool Model :=
  ResourcePool.singleton (model := Model) (.gate AlgorithmGate.Coordinate.singleQubit)

private lemma phase_pool (width : Nat) (path : (phaseCode width).Path) :
    (phaseCode width).resourcePool path ≤ width • phaseEvent := by
  let step := fun index => NumeratorRuntime.program width (phaseGate width index)
  have pointPool (index : Fin width) : (step index).eventCost ≤ phaseEvent := by
    exact ((NumeratorRuntime.program_cost width (phaseGate width index)).trans
      (EncodedBit.pauliZ_eventCost (QubitLayout.canonical _) .empty
        ((ReusedProduct.measuredWord width).bit index))).le
  have bound := PhaseCorrection.Stored.code_resourcePool_le
    (NumeratorMeasurement.input width) step phaseEvent pointPool (List.finRange width) path
  change (PhaseCorrection.Stored.code (NumeratorMeasurement.input width) step
    (List.finRange width)).resourcePool path ≤ _
  simpa only [List.length_finRange] using bound

private lemma inverse_pool (width : Nat) (modulus : Fin (2 ^ width + 1)) :
    (undo width modulus).eventCost = (ReusedProduct.compute width modulus).eventCost := by
  refine (AlgorithmGate.algorithmGate_oracleFreeAdjoints_eventCost .empty
    (ReusedProduct.compute width modulus)).trans ?_
  change Multiset.map (AlgorithmGate.oracleFreeEvent .empty) _ = _
  have eventId : AlgorithmGate.oracleFreeEvent .empty = id := by
    funext event
    cases event with
    | classicalOperation impossible => cases impossible
    | classicalQuery impossible => cases impossible
    | oracle impossible => cases impossible
    | gate _ => rfl
    | preparation _ => rfl
    | measurement _ => rfl
  rw [eventId, Multiset.map_id]

/-- The old native event ledger bounds every path through the fixed stored phase arms. -/
lemma code_budget (width : Nat) (modulus : Fin (2 ^ width + 1))
    (path : (code width modulus).Path) :
    (code width modulus).resourcePool path ≤ NativeProductCorrection.nativeBudget width := by
  let compute := ReusedProduct.compute width modulus
  let reverse := undo width modulus
  let placedCompute := NumeratorRuntime.program width compute
  let placedReverse := NumeratorRuntime.program width reverse
  have start : ResourcePool.ofList placedCompute.eventTrace ≤ VariableGidney.nativeBudget width :=
    (UnitaryCircuit.ofList_eventTrace_eq_eventCost placedCompute).le.trans
      ((NumeratorRuntime.program_cost width compute).le.trans (ReusedProduct.compute_budget _ _))
  have finish : ResourcePool.ofList placedReverse.eventTrace ≤ VariableGidney.nativeBudget width :=
    (UnitaryCircuit.ofList_eventTrace_eq_eventCost placedReverse).le.trans
      ((NumeratorRuntime.program_cost width reverse).le.trans
        ((inverse_pool width modulus).le.trans (ReusedProduct.compute_budget _ _)))
  change ResourcePool.ofList
    (placedCompute.eventTrace ++ ((phaseCode width).eventTrace path.2.1 ++
      placedReverse.eventTrace)) ≤ _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append]
  exact add_le_add start (add_le_add (phase_pool width path.2.1) finish)

/-- Every phase arm uses the same original physical frame and retained measurement cells. -/
lemma code_visitedContexts (width : Nat) (modulus : Fin (2 ^ width + 1))
    (path : (code width modulus).Path) :
    (code width modulus).visitedContexts path =
      [Ctx width] ++ (List.replicate (width + 1) (Ctx width) ++ [Ctx width]) := by
  let middle : List (RuntimeCtx .quantum) := (phaseCode width).visitedContexts path.2.1
  have middleVisits : middle = List.replicate (width + 1) (Ctx width) := by
    dsimp only [middle, phaseCode]
    rw [PhaseCorrection.Stored.code_visitedContexts, List.length_finRange]
  change [Ctx width] ++ (middle ++ [Ctx width]) = _
  rw [middleVisits]

end

end QuantumAlg.MeasuredUncompute.NumeratorCorrection.Fixed
