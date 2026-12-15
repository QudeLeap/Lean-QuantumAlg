/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.StateKernel
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Read

/-!
# Caller postconditions for random records with persistent service state

The same sample-dependent child record provides both its complete joint-state
equation and its caller Store postcondition. Actual workspace release retains
the child's service output and transports that postcondition through the real
push and pop operations.
-/

namespace QuantumAlg.Execution.ClassicalWorkspace

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

/-- Lexical allocation preserves each actual sample's caller postcondition and service output. -/
lemma withCellsFrom_sampleStateRecord_post {model : ExecutionModel}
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
      ∃ step : Store inner × model.HiddenState → Outcome →
        (Store inner × model.HiddenState) × (body cells distinct innerTransport separated).Path,
        (∀ (Reference : Register) {History : Type} [Fintype History]
          (state : State inner Reference (model.HiddenState × History)),
          (body cells distinct innerTransport separated).execute environment Reference state =
            (kernelChoice state (fun _ => distribution)).mapClassical (fun entry =>
              let result := step (entry.1.1, entry.1.2.1) entry.2
              (result.1.1, (result.1.2, (entry.1.2.2, result.2))))) ∧
        ∀ (source : Store outer) (before : Store inner) (hidden : model.HiddenState)
          (outcome : Outcome), innerTransport.ReadsAs source before →
            ∃ target : Store outer, Post outcome source target ∧
              innerTransport.ReadsAs target (step (before, hidden) outcome).1.1) :
    ∃ step : Store ctx × model.HiddenState → Outcome →
      (Store ctx × model.HiddenState) × (withCellsFrom transport shapes body).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (withCellsFrom transport shapes body).execute environment Reference state =
          (kernelChoice state (fun _ => distribution)).mapClassical (fun entry =>
            let result := step (entry.1.1, entry.1.2.1) entry.2
            (result.1.1, (result.1.2, (entry.1.2.2, result.2))))) ∧
      ∀ (source : Store outer) (before : Store ctx) (hidden : model.HiddenState)
        (outcome : Outcome), transport.ReadsAs source before →
          ∃ target : Store outer, Post outcome source target ∧
            transport.ReadsAs target (step (before, hidden) outcome).1.1 := by
  apply withCellsFrom_property transport shapes body
    (fun {inner} currentTransport code =>
      ∃ step : Store inner × model.HiddenState → Outcome →
        (Store inner × model.HiddenState) × code.Path,
        (∀ (Reference : Register) {History : Type} [Fintype History]
          (state : State inner Reference (model.HiddenState × History)),
          code.execute environment Reference state =
            (kernelChoice state (fun _ => distribution)).mapClassical (fun entry =>
              let result := step (entry.1.1, entry.1.2.1) entry.2
              (result.1.1, (result.1.2, (entry.1.2.2, result.2))))) ∧
        ∀ (source : Store outer) (before : Store inner) (hidden : model.HiddenState)
          (outcome : Outcome), currentTransport.ReadsAs source before →
            ∃ target : Store outer, Post outcome source target ∧
              currentTransport.ReadsAs target (step (before, hidden) outcome).1.1)
  · intro inner currentTransport key shape fresh code available
    obtain ⟨step, equation, correct⟩ := available
    refine ⟨Circuit.workspaceSampleStateRecord key shape fresh code step,
      Circuit.execute_workspaceSampleStateRecord distribution environment key shape fresh code
        step equation, ?_⟩
    intro source before hidden outcome reads
    obtain ⟨target, post, returned⟩ := correct source (before.pushWorkspace key shape fresh)
      hidden outcome (currentTransport.workspaceTransport_readsAs_pushWorkspace
        key shape fresh reads)
    exact ⟨target, post,
      currentTransport.workspaceTransport_readsAs_popWorkspace key shape fresh returned⟩
  · exact bodyContract

/-- Direct allocation returns the actual child service state and each sample's caller value. -/
lemma withCells_sampleStateRecord_post {model : ExecutionModel}
    {Outcome : Type} [Fintype Outcome] (distribution : PMF Outcome)
    (environment : model.Environment) (ctx : RuntimeCtx model.kind) (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (transport : Transport ctx inner) → cells.TransportSeparated transport →
        Circuit model inner inner)
    (Post : Outcome → Store ctx → Store ctx → Prop)
    (bodyContract : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (transport : Transport ctx inner)
      (separated : cells.TransportSeparated transport),
      ∃ step : Store inner × model.HiddenState → Outcome →
        (Store inner × model.HiddenState) × (body cells distinct transport separated).Path,
        (∀ (Reference : Register) {History : Type} [Fintype History]
          (state : State inner Reference (model.HiddenState × History)),
          (body cells distinct transport separated).execute environment Reference state =
            (kernelChoice state (fun _ => distribution)).mapClassical (fun entry =>
              let result := step (entry.1.1, entry.1.2.1) entry.2
              (result.1.1, (result.1.2, (entry.1.2.2, result.2))))) ∧
        ∀ (source : Store ctx) (before : Store inner) (hidden : model.HiddenState)
          (outcome : Outcome), transport.ReadsAs source before →
            ∃ target : Store ctx, Post outcome source target ∧
              transport.ReadsAs target (step (before, hidden) outcome).1.1) :
    ∃ step : Store ctx × model.HiddenState → Outcome →
      (Store ctx × model.HiddenState) × (withCells ctx shapes body).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (withCells ctx shapes body).execute environment Reference state =
          (kernelChoice state (fun _ => distribution)).mapClassical (fun entry =>
            let result := step (entry.1.1, entry.1.2.1) entry.2
            (result.1.1, (result.1.2, (entry.1.2.2, result.2))))) ∧
      ∀ (before : Store ctx × model.HiddenState) (outcome : Outcome),
        Post outcome before.1 (step before outcome).1.1 := by
  obtain ⟨step, equation, correct⟩ := withCellsFrom_sampleStateRecord_post distribution environment
    (Transport.id ctx) shapes body Post bodyContract
  refine ⟨step, equation, ?_⟩
  intro before outcome
  obtain ⟨target, post, returned⟩ := correct before.1 before.1 before.2 outcome
    (Transport.workspaceTransport_readsAs_id before.1)
  have same : (step before outcome).1.1 = target :=
    Transport.workspaceTransport_readsAs_id_iff.mp returned
  exact same.symm ▸ post

end

end QuantumAlg.Execution.ClassicalWorkspace
