/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Observation
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source.Terminal
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Read

/-! # Releasing the real lexical allocations preserves the lifted complete observation -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace AllocationSource

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

private lemma workspace_observation {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (body : Circuit model (ctx.addWorkspace key shape fresh) (ctx.addWorkspace key shape fresh))
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History))
    {observedShape : CShape} (read : CInputRef ctx observedShape) :
    observeStore ((Circuit.workspace ctx key shape fresh body).execute environment
        Reference state) (fun store => store.read read) =
      observeStore (body.execute environment Reference (state.pushWorkspace key shape fresh))
        (fun store => store.read (read.underWorkspace key shape fresh)) := by
  let after := body.execute environment Reference (state.pushWorkspace key shape fresh)
  change observeStore (State.popWorkspace key shape fresh after) _ = observeStore after _
  unfold observeStore State.popWorkspace
  let pop (entry : Store (ctx.addWorkspace key shape fresh) ×
      (model.HiddenState × (History × body.Path))) :=
    (Store.popWorkspace key shape fresh entry.1, entry.2)
  let observe (entry : Store ctx × (model.HiddenState × (History × body.Path))) :=
    entry.1.read read
  refine (ExecutionState.executionState_mapClassical_comp_instances
    (result := Classical.decEq observedShape.Value) after pop observe).trans ?_
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  exact Store.read_popWorkspace_underWorkspace key shape fresh entry.1 read

/-- The actual returned label and quantum-reference observation equal the terminal child read. -/
lemma withCells_observe_terminal {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (move : Transport outer inner) → cells.TransportSeparated move →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History))
    {observedShape : CShape} (read : CInputRef outer observedShape) :
    let terminal := terminalFrameFrom transport same shapes
    let entered := terminalStateFrom transport same Reference shapes state
    let handle := terminalCircuit transport same shapes body
    let after := handle.execute environment Reference entered
    let program := withCellsWithQuantumWiresFrom transport same shapes body
    (fun label => ((observeStore (program.execute environment Reference state)
      (fun store => store.read (transport.liftInput read))).block label).mass) =
      fun label => ((observeStore after (fun store => store.read
        (terminal.2.transport.liftInput read))).block label).mass := by
  induction shapes generalizing ctx with
  | nil => rfl
  | cons shape shapes ih =>
    let previous := terminalFrameFrom transport same shapes
    let earlier := terminalStateFrom transport same Reference shapes state
    have outer := ih transport same (fun cells distinct move separated wires extension =>
      quantumCellBody shape body cells distinct move separated wires extension) state
    let terminalHead := frameStep shape previous.2
    let key := previous.1.canonicalFreshKey
    let fresh := previous.1.canonicalFreshKey_fresh
    let child := body terminalHead.cells terminalHead.distinct terminalHead.transport
      terminalHead.separated terminalHead.same terminalHead.extension
    have actual := workspace_observation key shape fresh child environment Reference
      earlier (previous.2.transport.liftInput read)
    have removed := congrArg (fun state => fun label =>
      (state.block label).mass) actual
    change (fun label => _) = _
    refine outer.trans ?_
    let parent := Circuit.workspace previous.1 key shape fresh child
    change (fun label => ((observeStore (parent.execute environment Reference earlier)
      (fun store => store.read (previous.2.transport.liftInput read))).block label).mass) = _
    let carried := previous.2.transport.underWorkspace key shape fresh
    change _ = fun label => ((observeStore
      (child.execute environment Reference (earlier.pushWorkspace key shape fresh))
      (fun store => store.read (carried.liftInput read))).block label).mass
    dsimp only [carried]
    rw [Transport.liftInput_underWorkspace]
    exact removed

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
