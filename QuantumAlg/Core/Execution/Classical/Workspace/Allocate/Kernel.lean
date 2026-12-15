/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Induction
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Store
import all QuantumAlg.Core.Execution.Random.Kernel.Map

/-!
# Actual finite-kernel records through lexical workspace allocation

The source outcome is retained in each actual child's complete path. Pushing
and popping the real workspace changes only the record map around the same
existing finite kernel. Every original joint density block and every collision
keeps its full source mass. These laws introduce no instruction or sampler.
-/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Actual push, sample-indexed child record and pop, with the child's unchanged full path. -/
def workspaceSampleRecord {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {Outcome : Type} (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (code : Circuit model (ctx.addWorkspace key shape fresh) (ctx.addWorkspace key shape fresh))
    (step : Store (ctx.addWorkspace key shape fresh) → Outcome →
      Store (ctx.addWorkspace key shape fresh) × code.Path)
    (before : Store ctx) (outcome : Outcome) :
    Store ctx × (Circuit.workspace ctx key shape fresh code).Path :=
  let result := step (before.pushWorkspace key shape fresh) outcome
  (Store.popWorkspace key shape fresh result.1, result.2)

/-- A proved actual stochastic child retains the same finite source after lexical release. -/
lemma execute_workspaceSampleRecord {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {Outcome : Type} [Fintype Outcome] (distribution : PMF Outcome)
    (environment : model.Environment)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (code : Circuit model (ctx.addWorkspace key shape fresh) (ctx.addWorkspace key shape fresh))
    (step : Store (ctx.addWorkspace key shape fresh) → Outcome →
      Store (ctx.addWorkspace key shape fresh) × code.Path)
    (equation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State (ctx.addWorkspace key shape fresh) Reference (model.HiddenState × History)),
      code.execute environment Reference state =
        (kernelChoice state (fun _ => distribution)).mapClassical (fun entry =>
          let result := step entry.1.1 entry.2
          (result.1, (entry.1.2.1, (entry.1.2.2, result.2)))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (Circuit.workspace ctx key shape fresh code).execute environment Reference state =
      (kernelChoice state (fun _ => distribution)).mapClassical (fun entry =>
        let result := workspaceSampleRecord key shape fresh code step entry.1.1 entry.2
        (result.1, (entry.1.2.1, (entry.1.2.2, result.2)))) := by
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

/-- Actual allocation lifts a proved sample-indexed record and each outcome's
caller postcondition. -/
lemma withCellsFrom_sampleRecord_post {model : ExecutionModel}
    {Outcome : Type} [Fintype Outcome] (distribution : PMF Outcome)
    (environment : model.Environment) {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (innerTransport : Transport outer inner) → cells.TransportSeparated innerTransport →
        Circuit model inner inner)
    (Post : Outcome → Store outer → Store outer → Prop)
    (bodyContract : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (innerTransport : Transport outer inner)
      (separated : cells.TransportSeparated innerTransport),
      ∃ step : Store inner → Outcome →
        Store inner × (body cells distinct innerTransport separated).Path,
        (∀ (Reference : Register) {History : Type} [Fintype History]
          (state : State inner Reference (model.HiddenState × History)),
          (body cells distinct innerTransport separated).execute environment Reference state =
            (kernelChoice state (fun _ => distribution)).mapClassical (fun entry =>
              let result := step entry.1.1 entry.2
              (result.1, (entry.1.2.1, (entry.1.2.2, result.2))))) ∧
        ∀ (source : Store outer) (before : Store inner) (outcome : Outcome),
          innerTransport.ReadsAs source before →
            ∃ target : Store outer, Post outcome source target ∧
              innerTransport.ReadsAs target (step before outcome).1) :
    ∃ step : Store ctx → Outcome → Store ctx × (withCellsFrom transport shapes body).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (withCellsFrom transport shapes body).execute environment Reference state =
          (kernelChoice state (fun _ => distribution)).mapClassical (fun entry =>
            let result := step entry.1.1 entry.2
            (result.1, (entry.1.2.1, (entry.1.2.2, result.2))))) ∧
      ∀ (source : Store outer) (before : Store ctx) (outcome : Outcome),
        transport.ReadsAs source before →
          ∃ target : Store outer, Post outcome source target ∧
            transport.ReadsAs target (step before outcome).1 := by
  apply withCellsFrom_property transport shapes body
    (fun {inner} currentTransport code =>
      ∃ step : Store inner → Outcome → Store inner × code.Path,
        (∀ (Reference : Register) {History : Type} [Fintype History]
          (state : State inner Reference (model.HiddenState × History)),
          code.execute environment Reference state =
            (kernelChoice state (fun _ => distribution)).mapClassical (fun entry =>
              let result := step entry.1.1 entry.2
              (result.1, (entry.1.2.1, (entry.1.2.2, result.2))))) ∧
        ∀ (source : Store outer) (before : Store inner) (outcome : Outcome),
          currentTransport.ReadsAs source before →
            ∃ target : Store outer, Post outcome source target ∧
              currentTransport.ReadsAs target (step before outcome).1)
  · intro inner currentTransport key shape fresh code available
    obtain ⟨step, equation, correct⟩ := available
    refine ⟨Circuit.workspaceSampleRecord key shape fresh code step,
      Circuit.execute_workspaceSampleRecord distribution environment key shape fresh code step
        equation, ?_⟩
    intro source before outcome reads
    obtain ⟨target, post, returned⟩ := correct source (before.pushWorkspace key shape fresh)
      outcome (currentTransport.workspaceTransport_readsAs_pushWorkspace key shape fresh reads)
    exact ⟨target, post,
      currentTransport.workspaceTransport_readsAs_popWorkspace key shape fresh returned⟩
  · exact bodyContract

/-- Direct lexical allocation returns its actual caller store separately for every real outcome. -/
lemma withCells_sampleRecord_post {model : ExecutionModel}
    {Outcome : Type} [Fintype Outcome] (distribution : PMF Outcome)
    (environment : model.Environment) (ctx : RuntimeCtx model.kind) (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (transport : Transport ctx inner) → cells.TransportSeparated transport →
        Circuit model inner inner)
    (Post : Outcome → Store ctx → Store ctx → Prop)
    (bodyContract : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (transport : Transport ctx inner)
      (separated : cells.TransportSeparated transport),
      ∃ step : Store inner → Outcome → Store inner × (body cells distinct transport separated).Path,
        (∀ (Reference : Register) {History : Type} [Fintype History]
          (state : State inner Reference (model.HiddenState × History)),
          (body cells distinct transport separated).execute environment Reference state =
            (kernelChoice state (fun _ => distribution)).mapClassical (fun entry =>
              let result := step entry.1.1 entry.2
              (result.1, (entry.1.2.1, (entry.1.2.2, result.2))))) ∧
        ∀ (source : Store ctx) (before : Store inner) (outcome : Outcome),
          transport.ReadsAs source before →
            ∃ target : Store ctx, Post outcome source target ∧
              transport.ReadsAs target (step before outcome).1) :
    ∃ step : Store ctx → Outcome → Store ctx × (withCells ctx shapes body).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (withCells ctx shapes body).execute environment Reference state =
          (kernelChoice state (fun _ => distribution)).mapClassical (fun entry =>
            let result := step entry.1.1 entry.2
            (result.1, (entry.1.2.1, (entry.1.2.2, result.2))))) ∧
      ∀ (before : Store ctx) (outcome : Outcome), Post outcome before (step before outcome).1 := by
  obtain ⟨step, equation, correct⟩ := withCellsFrom_sampleRecord_post distribution environment
    (Transport.id ctx) shapes body Post bodyContract
  refine ⟨step, equation, ?_⟩
  intro before outcome
  obtain ⟨target, post, returned⟩ := correct before before outcome
    (Transport.workspaceTransport_readsAs_id before)
  have same : (step before outcome).1 = target :=
    Transport.workspaceTransport_readsAs_id_iff.mp returned
  simpa only [same] using post

end

end QuantumAlg.Execution.ClassicalWorkspace
