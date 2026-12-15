/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Observation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.PathResources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source.Terminal

/-! # Each positive returned path has an actual positive path before releasing the workspace -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace AllocationSource

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

private def PositivePath {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    (code : Circuit model pre post) (environment : model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (input : State pre Reference (model.HiddenState × History)) (good : code.Path → Prop) : Prop :=
  ∀ row, 0 < ((code.execute environment Reference input).block row).mass → good row.2.2.2

private lemma workspace_path_positive {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (child : Circuit model (ctx.addWorkspace key shape fresh) (ctx.addWorkspace key shape fresh))
    (environment : model.Environment) {Reference : Register} {H : Type} [Fintype H]
    (state : State ctx Reference (model.HiddenState × H))
    (row : Store ctx × (model.HiddenState × (H × child.Path)))
    (positive : 0 < (((Circuit.workspace ctx key shape fresh child).execute
      environment Reference state).block row).mass) :
    ∃ prior : Store (ctx.addWorkspace key shape fresh) × (model.HiddenState × (H × child.Path)),
      prior.2.2.2 = row.2.2.2 ∧
        0 < ((child.execute environment Reference (state.pushWorkspace key shape fresh)).block
          prior).mass := by
  let after := child.execute environment Reference (state.pushWorkspace key shape fresh)
  let pop (entry : Store (ctx.addWorkspace key shape fresh) ×
      (model.HiddenState × (H × child.Path))) :=
    (Store.popWorkspace key shape fresh entry.1, entry.2)
  have mapped : State.popWorkspace key shape fresh after = after.mapClassical pop :=
    ExecutionState.executionState_mapClassical_congr _ rfl
  have seen : 0 < ((State.popWorkspace key shape fresh after).block row).mass := positive
  rw [mapped] at seen
  obtain ⟨previous, exactRecord, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff after pop row).mp seen
  exact ⟨previous, congrArg (fun entry => entry.2.2.2) exactRecord, supported⟩

private def ScopedPathPredicate (model : ExecutionModel) :=
  ∀ {inner : RuntimeCtx model.kind} (code : Circuit model inner inner), code.Path → Prop

/-- Source-independent scoped typing preserves a bound proved on actual terminal positive paths. -/
lemma withCells_positive_terminal {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (move : Transport outer inner) → cells.TransportSeparated move →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner)
    (environment : model.Environment) (Reference : Register)
    {H : Type} [Fintype H] (state : State ctx Reference (model.HiddenState × H))
    (property : ScopedPathPredicate model)
    (lift : ∀ {inner : RuntimeCtx model.kind} (key : StorageKey) (shape : CShape)
      (fresh : key ∉ inner.keys)
      (code : Circuit model (inner.addWorkspace key shape fresh) (inner.addWorkspace key shape
        fresh)) (path : code.Path), property code path →
      property (Circuit.workspace inner key shape fresh code) path)
    (child : PositivePath (terminalCircuit transport same shapes body) environment
      (terminalStateFrom transport same Reference shapes state)
      (property (terminalCircuit transport same shapes body))) :
    PositivePath (withCellsWithQuantumWiresFrom transport same shapes body) environment state
      (property (withCellsWithQuantumWiresFrom transport same shapes body)) := by
  induction shapes generalizing ctx with
  | nil => exact child
  | cons shape shapes ih =>
    let earlier := terminalFrameFrom transport same shapes
    let next := frameStep shape earlier.2
    let key := earlier.1.canonicalFreshKey
    let fresh := earlier.1.canonicalFreshKey_fresh
    let actual := body next.cells next.distinct next.transport next.separated next.same
      next.extension
    let input := terminalStateFrom transport same Reference shapes state
    refine ih transport same (fun cells distinct placement apart wires extension =>
      quantumCellBody shape body cells distinct placement apart wires extension) state ?_
    intro row supported
    have observed : 0 < (((Circuit.workspace earlier.1 key shape fresh actual).execute
      environment Reference input).block row).mass := supported
    obtain ⟨prior, path, live⟩ :=
      workspace_path_positive key shape fresh actual environment input row observed
    have closed : property actual prior.2.2.2 := child prior live
    exact path ▸ lift key shape fresh actual prior.2.2.2 closed

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
