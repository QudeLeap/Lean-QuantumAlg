/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.History
import all QuantumAlg.Core.Execution.State.History
import all QuantumAlg.Core.Execution.Composition.Identity
import all QuantumAlg.Core.Execution.Classical.Workspace

/-! # Keep the actual chronological outcomes in comparisons of fixed circuits -/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

variable {model : ExecutionModel} {origin middle final : RuntimeCtx model.kind}
  {leftAlloc rightAlloc : Bool}
  (environment : model.Environment)

/-- The first real outcome can be relabeled before executing the second physical child. -/
lemma execute_seq_mapOutcomes {allocate : Bool}
    (first : Circuit model origin middle allocate) (second : Circuit model middle final allocate)
    {FirstOutcome SecondOutcome : Type} [Fintype FirstOutcome] [Fintype SecondOutcome]
    (head : first.Path → FirstOutcome) (tail : second.Path → SecondOutcome)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State origin Reference (model.HiddenState × History)) :
    (((first.seq second).execute environment Reference state).mapHistory fun entry =>
      (entry.1, (entry.2.1, (head entry.2.2.1, tail entry.2.2.2)))) =
      ((second.execute environment Reference
        ((first.execute environment Reference state).mapHistory fun entry =>
          (entry.1, (entry.2.1, head entry.2.2)))).mapHistory fun entry =>
        (entry.1, (entry.2.1.1, (entry.2.1.2, tail entry.2.2)))) := by
  have commute := execute_mapHistory second environment Reference
    (first.execute environment Reference state)
    (fun path : History × first.Path => (path.1, head path.2))
  rw [execute_seq, State.mapHistory_comp, commute, State.mapHistory_comp]
  rfl

/-- Related actual children conserve the full quantum state and all named chronological outcomes. -/
def SameOutcomes {Outcome : Type} [Fintype Outcome]
    {left : Circuit model origin final leftAlloc} {right : Circuit model origin final rightAlloc}
    (leftOutcome : left.Path → Outcome) (rightOutcome : right.Path → Outcome) : Prop :=
  ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State origin Reference (model.HiddenState × History)),
    ((left.execute environment Reference state).mapHistory fun entry =>
      (entry.1, (entry.2.1, leftOutcome entry.2.2))) =
    ((right.execute environment Reference state).mapHistory fun entry =>
      (entry.1, (entry.2.1, rightOutcome entry.2.2)))

/-- Combine the actual executions using their already agreed intermediate Store and matrix. -/
lemma SameOutcomes.seq {FirstOutcome SecondOutcome : Type}
    [Fintype FirstOutcome] [Fintype SecondOutcome]
    {leftHead : Circuit model origin middle leftAlloc} {rightHead : Circuit model origin middle
      rightAlloc}
    {leftTail : Circuit model middle final leftAlloc} {rightTail : Circuit model middle final
      rightAlloc}
    {leftFirst : leftHead.Path → FirstOutcome} {rightFirst : rightHead.Path → FirstOutcome}
    {leftSecond : leftTail.Path → SecondOutcome} {rightSecond : rightTail.Path → SecondOutcome}
    (head : SameOutcomes environment leftFirst rightFirst)
    (tail : SameOutcomes environment leftSecond rightSecond) :
    SameOutcomes environment (fun path : (leftHead.seq leftTail).Path =>
      (leftFirst path.1, leftSecond path.2)) (fun path : (rightHead.seq rightTail).Path =>
        (rightFirst path.1, rightSecond path.2)) := by
  intro Reference History _ state
  rw [execute_seq_mapOutcomes, execute_seq_mapOutcomes]
  let agreed := (rightHead.execute environment Reference state).mapHistory
    (fun entry => (entry.1, (entry.2.1, rightFirst entry.2.2)))
  have first := head Reference state
  have second := tail Reference agreed
  rw [first]
  have arranged := congrArg (fun result : State final Reference
      (model.HiddenState × ((History × FirstOutcome) × SecondOutcome)) =>
    result.mapHistory fun entry =>
      (entry.1, (entry.2.1.1, (entry.2.1.2, entry.2.2)))) second
  simpa only [State.mapHistory_comp, Function.comp_def] using arranged

/-- A common output projection can forget any outcome coordinates after exact comparison. -/
lemma SameOutcomes.map {Outcome Projected : Type} [Fintype Outcome] [Fintype Projected]
    {left : Circuit model origin final leftAlloc} {right : Circuit model origin final rightAlloc}
    {leftOutcome : left.Path → Outcome} {rightOutcome : right.Path → Outcome}
    (same : SameOutcomes environment leftOutcome rightOutcome) (project : Outcome → Projected) :
    SameOutcomes environment (fun path => project (leftOutcome path))
      (fun path => project (rightOutcome path)) := by
  intro Reference History _ state
  have projected := congrArg (fun output : State final Reference (model.HiddenState ×
    (History × Outcome)) =>
    output.mapHistory (fun entry => (entry.1, (entry.2.1, project entry.2.2))))
      (same Reference state)
  simpa only [State.mapHistory_comp, Function.comp_def] using projected

/-- An unchanged strict child can be used in the allocation-enabled chronology. -/
lemma SameOutcomes.embedIdentity (body : Circuit model origin origin false) :
    SameOutcomes environment
      (left := Circuit.embed (allowAllocation := true) (ContextEmbedding.identity origin) body)
      (right := body) _root_.id _root_.id := by
  intro Reference History _ state
  exact congrArg (fun output : State origin Reference (model.HiddenState × (History × body.Path)) =>
    output.mapHistory _root_.id) (execute_identity_embed body environment Reference state)

/-- The actual push and pop preserve the comparison inside each real lexical workspace. -/
lemma SameOutcomes.workspace (key : StorageKey) (shape : CShape) (fresh : key ∉ origin.keys)
    {left right : Circuit model (origin.addWorkspace key shape fresh)
      (origin.addWorkspace key shape fresh)}
    {Outcome : Type} [Fintype Outcome] {leftOutcome : left.Path → Outcome}
      {rightOutcome : right.Path → Outcome}
    (same : SameOutcomes environment leftOutcome rightOutcome) :
    SameOutcomes environment (left := Circuit.workspace origin key shape fresh left)
      (right := Circuit.workspace origin key shape fresh right) leftOutcome rightOutcome := by
  intro Reference History _ state
  simp only [execute_workspace, ← State.mapHistory_popWorkspace]
  exact congrArg (State.popWorkspace key shape fresh)
    (same Reference (state.pushWorkspace key shape fresh))

end

end QuantumAlg.Circuit
