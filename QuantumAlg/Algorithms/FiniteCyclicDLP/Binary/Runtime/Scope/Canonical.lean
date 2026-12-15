/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Observation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Input
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source.Terminal

/-! # The public run reads the output cell written inside its actual terminal frame -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace AllocationSource

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

local notation "m" => geometry.model G
local notation "pre" => inputContext geometry G
local notation "post" => resultContext geometry G
local notation "shapes" => controlShapes geometry ++ retryShapes geometry

private abbrev actualScopeFrame := terminalFrameFrom (Transport.id post) rfl shapes

private def actualScope (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth) :
    ScopedRounds geometry G (actualScopeFrame geometry G).1 :=
  let frame := (actualScopeFrame geometry G).2
  scopedRoundsAt geometry G fits frame.cells frame.distinct frame.transport frame.same
    frame.extension

private def canonicalBody (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    {inner : RuntimeCtx .quantum} (cells : Cells inner shapes)
    (distinct : cells.Distinct) (lift : Transport post inner) (_ : cells.TransportSeparated lift)
    (same : (post).quantumWires = inner.quantumWires) (extension : WorkspacePrefix post inner) :
    Circuit m inner inner := scopedBodyAt geometry G fits cells distinct lift same extension

private def actualBeforeScope (environment : (m).Environment) (Reference : Register)
    {H : Type} [Fintype H] (state : State pre Reference ((m).HiddenState × H)) :=
  let bank := (prepareBank geometry G).execute environment Reference state
  let samples := (allocateReadouts geometry G (capacity geometry)).execute
    environment Reference bank
  (allocateResult geometry G).execute environment Reference samples

private def actualScopeInput (environment : (m).Environment) (Reference : Register)
    {H : Type} [Fintype H] (state : State pre Reference ((m).HiddenState × H)) :=
  terminalStateFrom (Transport.id post) rfl Reference shapes
    (actualBeforeScope geometry G environment Reference state)

private lemma observation_to_output_atom {ctx : RuntimeCtx .quantum}
    {Reference : Register} {H Value : Type} [Fintype H] [Fintype Value]
    (state : State ctx Reference H) (normal : state.IsNormalized)
    (read : Store ctx → Value) (value : Value) :
    ((state.toPMF normal).map (fun row => read row.1)) value =
      ENNReal.ofReal ((observeStore state read).block value).mass := by
  rw [← ExecutionState.toPMF_mapClassical]
  rfl

private lemma observe_canonical_prefix {model : ExecutionModel}
    {start bank samples finalCtx : RuntimeCtx model.kind}
    (prepare : Circuit model start bank) (readouts : Circuit model bank samples)
    (allocate : Circuit model samples finalCtx) (work : Circuit model finalCtx finalCtx)
    (environment : model.Environment) (Reference : Register)
    {H Value : Type} [Fintype H] [Fintype Value]
    (state : State start Reference (model.HiddenState × H)) (read : Store finalCtx → Value) :
    observeStore ((prepare.seq (readouts.seq (allocate.seq work))).execute
      environment Reference state) read =
    observeStore (work.execute environment Reference (allocate.execute environment Reference
      (readouts.execute environment Reference (prepare.execute environment Reference state))))
      read := by
  let afterBank := prepare.execute environment Reference state
  let afterSamples := readouts.execute environment Reference afterBank
  refine (observeStore_seq prepare (readouts.seq (allocate.seq work))
    environment Reference state read).trans ?_
  refine (observeStore_seq readouts (allocate.seq work) environment Reference afterBank
    read).trans ?_
  exact observeStore_seq allocate work environment Reference afterSamples read

private lemma actual_terminal_code (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth) :
    terminalCircuit (model := m) (Transport.id post) rfl shapes
      (canonicalBody geometry G fits) =
      ScopedRounds.program geometry G (actualScope geometry G fits) := by
  unfold terminalCircuit canonicalBody scopedBodyAt actualScope
  let atEnd := actualScopeFrame geometry G
  change ScopedRounds.program geometry G
      (scopedRoundsAt geometry G fits atEnd.2.cells atEnd.2.distinct atEnd.2.transport
        atEnd.2.same atEnd.2.extension) = _
  rfl

private lemma actual_terminal_output (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth) :
    (terminalFrameFrom (Transport.id post) rfl shapes).2.transport.liftInput
      (.storage (resultRef geometry G).toCStorageRef) =
      .storage (actualScope geometry G fits).output.toCStorageRef := by
  let move := (actualScopeFrame geometry G).2.transport
  change move.liftInput (.storage (resultRef geometry G).toCStorageRef) =
    .storage (move.liftWrite (resultRef geometry G)).toCStorageRef
  exact Transport.liftWrite_input move (resultRef geometry G)

private def readFinal : Store post → CShape.Value (.option (.unsignedWord geometry.phaseWidth)) :=
  fun store => store.read (.storage (resultRef geometry G).toCStorageRef)

private lemma canonical_before_scope_observation (fits : geometry.orderWidth + 1 ≤
    geometry.phaseWidth) (environment : (m).Environment) (Reference : Register)
    {H : Type} [Fintype H] (state : State pre Reference ((m).HiddenState × H)) :
    observeStore ((canonicalCircuit geometry G fits).execute environment Reference state)
      (readFinal geometry G) =
    observeStore ((scopedBody geometry G fits).execute environment Reference
      (actualBeforeScope geometry G environment Reference state)) (readFinal geometry G) :=
  observe_canonical_prefix (prepareBank geometry G) (allocateReadouts geometry G
    (capacity geometry)) (allocateResult geometry G) (scopedBody geometry G fits)
    environment Reference state (readFinal geometry G)

private def observedCircuitMass {model : ExecutionModel} {before after : RuntimeCtx model.kind}
    (environment : model.Environment) (Reference : Register) {H : Type} [Fintype H]
    (state : State before Reference (model.HiddenState × H)) {Value : Type} [Fintype Value]
    (code : Circuit model before after) (read : Store after → Value) (label : Value) : ℝ :=
  ((observeStore (code.execute environment Reference state) read).block label).mass

private def observedExecutionMass {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (environment : model.Environment) (Reference : Register) {H : Type} [Fintype H]
    (state : State ctx Reference (model.HiddenState × H)) {shape : CShape}
    (code : Circuit model ctx ctx) (read : CInputRef ctx shape) (label : shape.Value) : ℝ :=
  observedCircuitMass environment Reference state code (fun store => store.read read) label

private lemma observe_bound_scope {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (requested : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner requested), cells.Distinct →
      (transport : Transport ctx inner) → cells.TransportSeparated transport →
      ctx.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner → Circuit model inner
        inner)
    (outer : Circuit model ctx ctx)
    (outerCode : outer = withCellsWithQuantumWiresFrom (Transport.id ctx) rfl requested body)
    (environment : model.Environment) (Reference : Register) {H : Type} [Fintype H]
    (state : State ctx Reference (model.HiddenState × H)) {shape : CShape}
    (read : CInputRef ctx shape)
    (inner : Circuit model (terminalFrameFrom (Transport.id ctx) rfl requested).1
      (terminalFrameFrom (Transport.id ctx) rfl requested).1)
    (innerCode : terminalCircuit (Transport.id ctx) rfl requested body = inner)
    (innerRead : CInputRef (terminalFrameFrom (Transport.id ctx) rfl requested).1 shape)
    (sameRead : (terminalFrameFrom (Transport.id ctx) rfl requested).2.transport.liftInput read =
      innerRead) :
    observedExecutionMass environment Reference state outer read =
      observedExecutionMass environment Reference
        (terminalStateFrom (Transport.id ctx) rfl Reference requested state) inner innerRead := by
  let entered := terminalStateFrom (Transport.id ctx) rfl Reference requested state
  have original := withCells_observe_terminal (Transport.id ctx) rfl requested body environment
    Reference state read
  have prefixLaw := congrArg₂ (observedExecutionMass environment Reference state)
    outerCode (Transport.liftInput_id read).symm
  have childLaw := congrArg₂ (observedExecutionMass environment Reference entered)
    innerCode sameRead
  exact prefixLaw.trans (original.trans childLaw)

private lemma scoped_observation_on_state (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (environment : (m).Environment) (Reference : Register) {H : Type} [Fintype H]
    (state : State post Reference ((m).HiddenState × H)) :
    let stage := actualScope geometry G fits
    let entered := terminalStateFrom (Transport.id post) rfl Reference shapes state
    observedExecutionMass environment Reference state (scopedBody geometry G fits)
      (.storage (resultRef geometry G).toCStorageRef) =
    observedExecutionMass environment Reference entered (ScopedRounds.program geometry G stage)
      (.storage stage.output.toCStorageRef) :=
  observe_bound_scope (model := m) shapes (canonicalBody geometry G fits)
    (scopedBody geometry G fits) rfl environment Reference state
    (.storage (resultRef geometry G).toCStorageRef)
    (ScopedRounds.program geometry G (actualScope geometry G fits))
    (actual_terminal_code geometry G fits)
    (.storage (actualScope geometry G fits).output.toCStorageRef)
    (actual_terminal_output geometry G fits)

/-- The result atom of the same formal run is observed after its literal pushes and releases. -/
lemma canonical_execute_observation (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (environment : (m).Environment) (Reference : Register) {H : Type} [Fintype H]
    (state : State pre Reference ((m).HiddenState × H)) :
    let stage := actualScope geometry G fits
    let entered := actualScopeInput geometry G environment Reference state
    ∀ label,
      observedCircuitMass environment Reference state (canonicalCircuit geometry G fits)
        (readFinal geometry G) label =
      observedExecutionMass environment Reference entered (ScopedRounds.program geometry G stage)
        (.storage stage.output.toCStorageRef) label := by
  dsimp only
  intro label
  have outside := canonical_before_scope_observation geometry G fits environment Reference state
  have inside := scoped_observation_on_state geometry G fits environment Reference
    (actualBeforeScope geometry G environment Reference state)
  exact (congrArg (fun shown => (shown.block label).mass) outside).trans (congrFun inside label)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
