/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Induction
import all QuantumAlg.Core.Execution.Random.Kernel.Map

/-!
# Finite random records with persistent service state through lexical storage

Lexical allocation preserves the original finite random distribution and the
complete child path. Each child can update its persistent service state as
well as its classical store. Releasing temporary storage retains that actual
service result and every prior history and reference block.
-/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Push and pop actual workspace around a sample-dependent store and service update. -/
def workspaceSampleStateRecord {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {Outcome : Type} (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (code : Circuit model (ctx.addWorkspace key shape fresh) (ctx.addWorkspace key shape fresh))
    (step : Store (ctx.addWorkspace key shape fresh) × model.HiddenState → Outcome →
      (Store (ctx.addWorkspace key shape fresh) × model.HiddenState) × code.Path)
    (before : Store ctx × model.HiddenState) (outcome : Outcome) :
    (Store ctx × model.HiddenState) × (Circuit.workspace ctx key shape fresh code).Path :=
  let result := step (before.1.pushWorkspace key shape fresh, before.2) outcome
  ((Store.popWorkspace key shape fresh result.1.1, result.1.2), result.2)

/-- Releasing one real workspace cell preserves the child's actual service result. -/
lemma execute_workspaceSampleStateRecord {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {Outcome : Type} [Fintype Outcome] (distribution : PMF Outcome)
    (environment : model.Environment)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (code : Circuit model (ctx.addWorkspace key shape fresh) (ctx.addWorkspace key shape fresh))
    (step : Store (ctx.addWorkspace key shape fresh) × model.HiddenState → Outcome →
      (Store (ctx.addWorkspace key shape fresh) × model.HiddenState) × code.Path)
    (equation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State (ctx.addWorkspace key shape fresh) Reference (model.HiddenState × History)),
      code.execute environment Reference state =
        (kernelChoice state (fun _ => distribution)).mapClassical (fun entry =>
          let result := step (entry.1.1, entry.1.2.1) entry.2
          (result.1.1, (result.1.2, (entry.1.2.2, result.2)))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (Circuit.workspace ctx key shape fresh code).execute environment Reference state =
      (kernelChoice state (fun _ => distribution)).mapClassical (fun entry =>
        let result := workspaceSampleStateRecord key shape fresh code step
          (entry.1.1, entry.1.2.1) entry.2
        (result.1.1, (result.1.2, (entry.1.2.2, result.2)))) := by
  rw [execute_workspace, equation]
  dsimp only [State.popWorkspace, State.pushWorkspace]
  erw [kernelChoice_mapClassical (R := Register.prod ctx.register Reference)
    (afterMap := Classical.decEq _)]
  erw [ExecutionState.executionState_mapClassical_comp_instances
      (R := Register.prod ctx.register Reference) (result := inferInstance),
    ExecutionState.executionState_mapClassical_comp_instances
      (R := Register.prod ctx.register Reference) (result := inferInstance)]
  exact ExecutionState.executionState_mapClassical_congr
    (D := Store ctx × (model.HiddenState × (History × code.Path)))
    (kernelChoice state (fun _ => distribution)) rfl

end

end QuantumAlg.Circuit

namespace QuantumAlg.Execution.ClassicalWorkspace

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Actual lexical allocation lifts the full store, service and path record of each sample. -/
lemma withCellsFrom_sampleStateRecord {model : ExecutionModel}
    {Outcome : Type} [Fintype Outcome] (distribution : PMF Outcome)
    (environment : model.Environment) {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (innerTransport : Transport outer inner) → cells.TransportSeparated innerTransport →
        Circuit model inner inner)
    (bodyContract : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (innerTransport : Transport outer inner)
      (separated : cells.TransportSeparated innerTransport),
      ∃ step : Store inner × model.HiddenState → Outcome →
        (Store inner × model.HiddenState) × (body cells distinct innerTransport separated).Path,
        ∀ (Reference : Register) {History : Type} [Fintype History]
          (state : State inner Reference (model.HiddenState × History)),
          (body cells distinct innerTransport separated).execute environment Reference state =
            (kernelChoice state (fun _ => distribution)).mapClassical (fun entry =>
              let result := step (entry.1.1, entry.1.2.1) entry.2
              (result.1.1, (result.1.2, (entry.1.2.2, result.2))))) :
    ∃ step : Store ctx × model.HiddenState → Outcome →
      (Store ctx × model.HiddenState) × (withCellsFrom transport shapes body).Path,
      ∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (withCellsFrom transport shapes body).execute environment Reference state =
          (kernelChoice state (fun _ => distribution)).mapClassical (fun entry =>
            let result := step (entry.1.1, entry.1.2.1) entry.2
            (result.1.1, (result.1.2, (entry.1.2.2, result.2)))) := by
  apply withCellsFrom_property transport shapes body
    (fun {inner} _currentTransport code =>
      ∃ step : Store inner × model.HiddenState → Outcome →
        (Store inner × model.HiddenState) × code.Path,
        ∀ (Reference : Register) {History : Type} [Fintype History]
          (state : State inner Reference (model.HiddenState × History)),
          code.execute environment Reference state =
            (kernelChoice state (fun _ => distribution)).mapClassical (fun entry =>
              let result := step (entry.1.1, entry.1.2.1) entry.2
              (result.1.1, (result.1.2, (entry.1.2.2, result.2)))))
  · intro inner _currentTransport key shape fresh code available
    obtain ⟨step, equation⟩ := available
    exact ⟨Circuit.workspaceSampleStateRecord key shape fresh code step,
      Circuit.execute_workspaceSampleStateRecord distribution environment key shape fresh code
        step equation⟩
  · exact bodyContract

end

end QuantumAlg.Execution.ClassicalWorkspace
