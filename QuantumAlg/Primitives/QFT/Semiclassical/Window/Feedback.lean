/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Ports
import all QuantumAlg.Primitives.QFT.Source
import all QuantumAlg.Components.Gates.Construction
import all QuantumAlg.Components.Gates.PhaseOperator

import all QuantumAlg.Core.Execution.Selected.Conditional
import Lean.Elab.Tactic.Omega

/-!
# Actual same-stream feedback from earlier windows

The original retained cell selects a placed native negative Fourier phase.
Future cells and the other stream contribute the identity circuit. The
interpreter equations retain complete stores, history and arbitrary reference;
no outcome is supplied as a mathematical replacement for a stored read.
-/

namespace QuantumAlg.QuantumFourierTransform.Semiclassical.Window.Feedback

noncomputable section

open Execution

local instance {α : Type} : DecidableEq α := Classical.decEq α
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}

def phaseProgram (ports : Ports ctx totalBits active) (previous : BitPosition totalBits)
    (current : Fin active) (value : CShape.Value (.finite 2)) :
    UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout :=
  match value with
  | .finite bit => if bit.val = 1 then
      Gate.singleQubitAt ctx.quantumLayout oracles
        (phaseGateOp (-Source.phaseAngle ((ports.position current).val - previous.2.val - 1)))
        (ports.wires current) (ports.qubits current)
    else UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout

/-- One real retained result chooses the actual native phase word. -/
def selected (ports : Ports ctx totalBits active) (previous : BitPosition totalBits)
    (current : Fin active) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  .ifOutcome (.storage (ports.results previous).toCStorageRef) (1 : Fin 2)
    (.unitary (phaseProgram ports previous current (.finite 1)))
    (.unitary (phaseProgram ports previous current (.finite 0)))

def one (ports : Ports ctx totalBits active) (previous : BitPosition totalBits)
    (current : Fin active) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  if ports.past previous then
    selected (oracles := oracles) (operations := operations) (services := services)
      ports previous current
  else Circuit.id (model := .quantum AlgorithmGate.model oracles operations services)
    (allowAllocation := false) ctx

lemma one_of_past (ports : Ports ctx totalBits active) (previous : BitPosition totalBits)
    (current : Fin active) (prior : ports.past previous) :
    one (oracles := oracles) (operations := operations) (services := services)
        ports previous current = selected ports previous current := by
  simp only [one, ite_eq_left prior]

lemma one_of_other_stream (ports : Ports ctx totalBits active)
    (previous : BitPosition totalBits) (current : Fin active)
    (other : previous.1 ≠ ports.stream) :
    one (oracles := oracles) (operations := operations) (services := services)
        ports previous current =
      Circuit.id (model := .quantum AlgorithmGate.model oracles operations services)
        (allowAllocation := false) ctx := by
  simp only [one, Ports.past, other, false_and, ↓reduceIte]

lemma one_of_future (ports : Ports ctx totalBits active) (previous : BitPosition totalBits)
    (current : Fin active) (future : ports.start ≤ previous.2.val) :
    one (oracles := oracles) (operations := operations) (services := services)
        ports previous current =
      Circuit.id (model := .quantum AlgorithmGate.model oracles operations services)
        (allowAllocation := false) ctx := by
  have excluded : ¬ports.past previous := fun prior => (Nat.not_lt_of_ge future) prior.2
  simp only [one, ite_eq_right excluded]

/-- Any Fin2 input selects the matching one of two fixed values without evaluating a decision. -/
private lemma finiteTwo_choice {Result : Type*} (evaluate : Fin 2 → Result) (bit : Fin 2)
    (decision : Decidable (bit = 1)) :
    (if @decide (bit = 1) decision then evaluate 1 else evaluate 0) = evaluate bit := by
  by_cases chosen : bit = 1
  · rw [ite_eq_left (@decide_eq_true (bit = 1) decision chosen), chosen]
  · rw [ite_eq_right (fun selected => chosen (@of_decide_eq_true (bit = 1) decision selected))]
    have different : bit.val ≠ 1 := fun same => chosen (Fin.ext same)
    have zero : bit = 0 := by
      apply Fin.ext
      have bounded := bit.isLt
      omega
    rw [zero]

private lemma phaseProgram_fixed (ports : Ports ctx totalBits active)
    (previous : BitPosition totalBits) (current : Fin active)
    (value : CShape.Value (.finite 2)) {decision : Decidable (value.toFin = 1)} :
    (if @decide (value.toFin = 1) decision then
      phaseProgram (oracles := oracles) ports previous current
        (.finite 1) else phaseProgram ports previous current (.finite 0)) =
      phaseProgram ports previous current value := by
  cases value with
  | finite bit =>
      exact finiteTwo_choice
        (fun chosen => phaseProgram (oracles := oracles) ports previous current (.finite chosen))
        bit decision

/-- Matrix and Reference extension follow a proved program equality without unfolding gates. -/
private lemma phaseOperator_fixed (ports : Ports ctx totalBits active)
    (previous : BitPosition totalBits) (current : Fin active)
    (value : CShape.Value (.finite 2)) (quantum : oracles.Interpretation) (Reference : Register)
    {decision : Decidable (value.toFin = 1)} :
    UnitaryOperator.prodTensor
        ((if @decide (value.toFin = 1) decision then
          phaseProgram (oracles := oracles) ports previous current (.finite 1)
          else phaseProgram ports previous current (.finite 0)).matrix quantum)
        (1 : UnitaryOperator Reference) =
      UnitaryOperator.prodTensor
        ((phaseProgram ports previous current value).matrix quantum)
        (1 : UnitaryOperator Reference) :=
  congrArg (fun program : UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout =>
    UnitaryOperator.prodTensor (program.matrix quantum) (1 : UnitaryOperator Reference))
    (phaseProgram_fixed (decision := decision) ports previous current value)

/-- The comparison records the complete selected native path for its actual stored bit. -/
def selectedStoredPath (ports : Ports ctx totalBits active) (previous : BitPosition totalBits)
    (current : Fin active) (stored : Store ctx) :
    (selected (oracles := oracles) (operations := operations) (services := services)
      ports previous current).Path :=
  if decide ((stored.read (.storage (ports.results previous).toCStorageRef)).toFin = 1) then
    Sum.inl () else Sum.inr ()

/-- Boolean choice does not depend on the implementation of a correct proposition decision. -/
private lemma decideChoice_congr {Result : Type*} (proposition : Prop)
    (first second : Decidable proposition) (yes no : Result) :
    (if @decide proposition first then yes else no) =
      (if @decide proposition second then yes else no) := by
  cases Subsingleton.elim first second
  rfl

/-- The complete stored comparison path is independent of its correct equality decision. -/
private lemma selectedStoredPath_decision (ports : Ports ctx totalBits active)
    (previous : BitPosition totalBits) (current : Fin active) (stored : Store ctx)
    (decision : Decidable
      ((stored.read (.storage (ports.results previous).toCStorageRef)).toFin = 1)) :
    (if @decide ((stored.read (.storage (ports.results previous).toCStorageRef)).toFin = 1)
        decision then (Sum.inl () : Unit ⊕ Unit) else Sum.inr ()) =
      selectedStoredPath (oracles := oracles) (operations := operations) (services := services)
        ports previous current stored := by
  exact decideChoice_congr _ decision _ (Sum.inl () : Unit ⊕ Unit) (Sum.inr ())

/-- A two-valued result is reconstructed exactly from its complete comparison path. -/
def selectedStoredValue (ports : Ports ctx totalBits active)
    (previous : BitPosition totalBits) (current : Fin active)
    (path : (selected (oracles := oracles) (operations := operations) (services := services)
      ports previous current).Path) : CShape.Value (.finite 2) :=
  match path with
  | Sum.inl _ => .finite 1
  | Sum.inr _ => .finite 0

private lemma finiteValue_rebuild (value : CShape.Value (.finite 2)) :
    CShape.Value.finite value.toFin = value := by
  cases value
  rfl

/-- Reconstruct a finite value using the actual typed path decoder and its two exact arms. -/
private lemma finiteTwo_path_rebuild {Path : Type}
    (decode : Path → CShape.Value (.finite 2)) (whenOne whenZero : Path)
    (one : decode whenOne = CShape.Value.finite (cardinality := 2) 1)
    (zero : decode whenZero = CShape.Value.finite (cardinality := 2) 0)
    (value : CShape.Value (.finite 2)) (decision : Decidable (value.toFin = 1)) :
    decode (if @decide (value.toFin = 1) decision then whenOne else whenZero) = value := by
  have distribute :
      decode (if @decide (value.toFin = 1) decision then whenOne else whenZero) =
        (if @decide (value.toFin = 1) decision then decode whenOne else decode whenZero) := by
    cases @decide (value.toFin = 1) decision <;> rfl
  rw [one, zero] at distribute
  exact distribute.trans
    ((finiteTwo_choice (fun bit : Fin 2 => CShape.Value.finite (cardinality := 2) bit)
      value.toFin decision).trans (finiteValue_rebuild value))

/-- Complete comparison records retain the same raw Fin2 value, including the zero arm. -/
lemma selectedStoredValue_path (ports : Ports ctx totalBits active)
    (previous : BitPosition totalBits) (current : Fin active) (stored : Store ctx) :
    selectedStoredValue (oracles := oracles) (operations := operations) (services := services)
        ports previous current
        (selectedStoredPath (oracles := oracles) (operations := operations) (services := services)
          ports previous current stored) =
      stored.read (.storage (ports.results previous).toCStorageRef) := by
  let value := stored.read (.storage (ports.results previous).toCStorageRef)
  let decision : Decidable (value.toFin = 1) := inferInstance
  have pathEquation := selectedStoredPath_decision (oracles := oracles)
    (operations := operations) (services := services) ports previous current stored decision
  refine (congrArg
    (selectedStoredValue (oracles := oracles) (operations := operations) (services := services)
      ports previous current) pathEquation.symm).trans ?_
  exact finiteTwo_path_rebuild
    (selectedStoredValue (oracles := oracles) (operations := operations) (services := services)
      ports previous current) (Sum.inl ()) (Sum.inr ()) rfl rfl value decision

/-- Pointwise operator and record equalities transport a full mixed state without unfolding it. -/
private lemma unitaryRecord_congr {Source Target : Type} [Fintype Source] [Fintype Target]
    {System : Register} {first second : DecidableEq Target}
    (state : ExecutionState Source System) (before after : Source → UnitaryOperator System)
    (beforeRecord afterRecord : Source → Target)
    (operatorEquation : ∀ entry, before entry = after entry)
    (recordEquation : ∀ entry, beforeRecord entry = afterRecord entry) :
    @ExecutionState.mapClassical Source Target _ _ System first
        (state.applyUnitary before) beforeRecord =
      @ExecutionState.mapClassical Source Target _ _ System second
        (state.applyUnitary after) afterRecord := by
  have same : before = after := funext operatorEquation
  cases same
  exact ExecutionState.executionState_mapClassical_congr _ (funext recordEquation)

/-- Exact history records the value read from that same actual retained cell. -/
lemma selected_execute (ports : Ports ctx totalBits active) (previous : BitPosition totalBits)
    (current : Fin active)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    ((selected ports previous current).execute environment Reference state) =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((phaseProgram ports previous current
          (entry.1.read (.storage (ports.results previous).toCStorageRef))).matrix
            environment.quantum) (1 : UnitaryOperator Reference)).mapClassical
          (fun entry => (entry.1, (entry.2.1,
            (entry.2.2, selectedStoredPath (oracles := oracles) (operations := operations)
              (services := services) ports previous current entry.1)))) := by
  have actual := Circuit.ifOutcomeUnitary_execute
    (gates := AlgorithmGate.model) (oracles := oracles) (operations := operations)
    (services := services) (ctx := ctx) (dimension := 2) (allowAllocation := false)
    (.storage (ports.results previous).toCStorageRef) (1 : Fin 2)
    (phaseProgram ports previous current (.finite 1))
    (phaseProgram ports previous current (.finite 0)) environment state
  refine actual.trans (unitaryRecord_congr
    (Source := Store ctx × (services.HiddenState × History))
    (Target := Store ctx × (services.HiddenState × (History × (Unit ⊕ Unit))))
    state _ _ _ _ ?_ ?_)
  · intro entry
    exact phaseOperator_fixed ports previous current
      (entry.1.read (.storage (ports.results previous).toCStorageRef))
      environment.quantum Reference
  · intro entry
    exact congrArg (fun path : Unit ⊕ Unit => (entry.1, (entry.2.1, (entry.2.2, path))))
      (selectedStoredPath_decision (oracles := oracles) (operations := operations)
        (services := services) ports previous current entry.1 _)

/-- The full original store selects its native matrix on the entire reference-correlated block. -/
lemma selected_store_matrix (ports : Ports ctx totalBits active)
    (previous : BitPosition totalBits) (current : Fin active)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) (stored : Store ctx) :
    (ExecutionState.filterClassical
      ((selected ports previous current).execute environment Reference state)
        (fun entry => entry.1 = stored)).quantumMarginal.matrix =
      (DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor
          ((phaseProgram ports previous current
            (stored.read (.storage (ports.results previous).toCStorageRef))).matrix
              environment.quantum) (1 : UnitaryOperator Reference))
        (state.filterClassical (fun entry => entry.1 = stored)).quantumMarginal).matrix := by
  have actual := Circuit.ifOutcomeUnitary_store_matrix
    (gates := AlgorithmGate.model) (oracles := oracles) (operations := operations)
    (services := services) (ctx := ctx) (dimension := 2) (allowAllocation := false)
    (.storage (ports.results previous).toCStorageRef) (1 : Fin 2)
    (phaseProgram ports previous current (.finite 1))
    (phaseProgram ports previous current (.finite 0)) environment state stored
  exact actual.trans (congrArg
    (fun operator : UnitaryOperator (ctx.register.prod Reference) =>
      (DensityOperator.applyUnitary operator
        (state.filterClassical (fun entry => entry.1 = stored)).quantumMarginal).matrix)
    (phaseOperator_fixed ports previous current
      (stored.read (.storage (ports.results previous).toCStorageRef))
      environment.quantum Reference))

/-- The selected phase charges precisely one native one-qubit event or the empty trace. -/
lemma phaseProgram_eventTrace (ports : Ports ctx totalBits active)
    (previous : BitPosition totalBits) (current : Fin active)
    (value : CShape.Value (.finite 2)) :
    (phaseProgram (oracles := oracles) ports previous current value).eventTrace
        operations services =
      if value.toFin.val = 1 then [.gate .singleQubit] else [] := by
  cases value with
  | finite bit =>
      dsimp only [phaseProgram, CShape.Value.toFin]
      by_cases selected : bit.val = 1
      · simp only [selected, ↓reduceIte]
        rfl
      · simp only [selected, ↓reduceIte]
        rfl

end

end QuantumAlg.QuantumFourierTransform.Semiclassical.Window.Feedback
