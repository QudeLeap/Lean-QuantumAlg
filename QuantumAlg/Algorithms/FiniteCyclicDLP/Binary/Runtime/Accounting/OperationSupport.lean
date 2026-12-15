/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Trace.Composition
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Components.Classical.Model.BitWord.Execution

/-! # Native word-coordinate support follows the paid syntax -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

/-- A fixed-wire preparation uses known native operations without preparing or measuring wires. -/
private def OperationSyntax {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {allocate : Bool} (allowed : model.ClassicalCoordinate → Prop)
    (code : Circuit model pre post allocate) : Prop :=
  match code with
  | .classical application => allowed (model.classicalOperations.coordinate application.token)
  | .prepareZero .. | .measureZ .. => False
  | .seq first next => OperationSyntax allowed first ∧ OperationSyntax allowed next
  | .ifBit _ yes no => OperationSyntax allowed yes ∧ OperationSyntax allowed no
  | .ifOutcome _ _ yes no => OperationSyntax allowed yes ∧ OperationSyntax allowed no
  | .iterate _ body => OperationSyntax allowed body
  | .workspace _ _ _ _ body => OperationSyntax allowed body
  | .embed _ body => OperationSyntax allowed body
  | .quantumLayoutView _ body => OperationSyntax allowed body
  | @Circuit.parallelClassical operations leftService rightService _ _ _ _ _ _ first next =>
      OperationSyntax (model := .classical operations leftService) allowed first ∧
        OperationSyntax (model := .classical operations rightService) allowed next
  | @Circuit.parallelQuantum gates oracles operations leftService rightService _ _ _ _ _ _
      first next =>
      OperationSyntax (model := .quantum gates oracles operations leftService) allowed first ∧
        OperationSyntax (model := .quantum gates oracles operations rightService) allowed next
  | _ => True

private def allowedEvent {model : ExecutionModel} (allowed : model.ClassicalCoordinate → Prop) :
    Resource.Event model → Prop
  | .classicalOperation coordinate => allowed coordinate
  | .preparation _ | .measurement _ => False
  | _ => True

private lemma parallel_events_allowed {A B C : Type} {xs : List A} {ys : List B}
    {left : A → C} {right : B → C} {allowed : C → Prop}
    (before : ∀ event ∈ xs, allowed (left event)) (after : ∀ event ∈ ys, allowed (right event)) :
    ∀ event ∈ xs.map left ++ ys.map right, allowed event := by
  intro event found
  rcases List.mem_append.mp found with hit | hit
  · obtain ⟨original, chosen, rfl⟩ := List.mem_map.mp hit
    exact before original chosen
  · obtain ⟨original, chosen, rfl⟩ := List.mem_map.mp hit
    exact after original chosen

/-- The fixed-wire certificate covers the event trace of every stored path. -/
private lemma operation_events_allowed {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} {allocate : Bool}
    (code : Circuit model pre post allocate) (allowed : model.ClassicalCoordinate → Prop)
    (certificate : OperationSyntax allowed code) (path : code.Path) :
    ∀ event ∈ code.eventTrace path, allowedEvent allowed event := by
  induction code with
  | id | retain => exact fun _ impossible => (List.not_mem_nil impossible).elim
  | classical application =>
    intro event member
    have same := List.mem_singleton.mp member
    cases same
    simpa only [allowedEvent, OperationSyntax] using certificate
  | classicalQuery | wordQuery =>
    intro event member
    cases List.mem_singleton.mp member
    exact True.intro
  | @operandGate gates oracles ctx operations services allocation token num den application =>
    intro event member
    change event ∈ application.eventTrace oracles operations services path at member
    rw [GateModel.Operands.gateOperands_eventTrace] at member
    cases List.mem_singleton.mp member
    exact True.intro
  | @unitary gates oracles ctx operations services allocation program =>
    intro event member
    have absent (event : Resource.Event (.quantum gates oracles operations services))
        (zero : ResourcePool.count event (program.eventCost operations services) = 0) :
        event ∉ program.eventTrace operations services := by
      let count := ResourcePool.count event
      have matched := congrArg count (program.ofList_eventTrace_eq_eventCost operations services)
      exact Multiset.count_eq_zero.mp (matched.trans zero)
    cases event with
    | classicalOperation coordinate =>
      exact (absent (.classicalOperation coordinate)
        (program.unitaryCircuit_event_count_classical_context operations services _) member).elim
    | preparation dimension =>
      exact absent (.preparation dimension)
        (program.unitaryCircuit_event_count_classical_context operations services _) member
    | measurement dimension =>
      exact absent (.measurement dimension)
        (program.unitaryCircuit_event_count_classical_context operations services _) member
    | classicalQuery | gate | oracle => exact True.intro
  | prepareZero | measureZ => exact certificate.elim
  | seq first next left right =>
    intro event member
    rcases List.mem_append.mp member with found | found
    · exact left allowed certificate.1 path.1 event found
    · exact right allowed certificate.2 path.2 event found
  | ifBit input yes no left right | ifOutcome input _ yes no left right =>
    cases path with
    | inl chosen => exact left allowed certificate.1 chosen
    | inr chosen => exact right allowed certificate.2 chosen
  | iterate count body ih =>
    intro event member
    obtain ⟨trace, chosen, found⟩ := List.mem_flatten.mp member
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp chosen
    exact ih allowed certificate (path index) event found
  | workspace ctx key shape fresh body ih => exact ih allowed certificate path
  | embed move body ih => exact ih allowed certificate path
  | quantumLayoutView view body ih => exact ih allowed certificate path
  | parallelClassical join separates first next left right =>
    apply parallel_events_allowed
    · intro event found
      cases event with
      | classicalOperation coordinate =>
        exact left allowed certificate.1 path.1 _ found
      | classicalQuery _ => exact True.intro
      | gate impossible | oracle impossible | preparation impossible | measurement impossible =>
        exact nomatch impossible
    · intro event found
      cases event with
      | classicalOperation coordinate =>
        exact right allowed certificate.2 path.2 _ found
      | classicalQuery _ => exact True.intro
      | gate impossible | oracle impossible | preparation impossible | measurement impossible =>
        exact nomatch impossible
  | parallelQuantum join separates first next left right =>
    apply parallel_events_allowed
    · intro event found
      cases event <;> exact left allowed certificate.1 path.1 _ found
    · intro event found
      cases event <;> exact right allowed certificate.2 path.2 _ found

private lemma instruction_operationSyntax {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {input output : CShape}
    (allowed : model.ClassicalCoordinate → Prop)
    (op : ClassicalOp input output ctx ctx) (allocate : Bool)
    (selected : allowed (BitWord.selectedCoordinate (execution := model) op.label)) :
    OperationSyntax allowed (BitWord.instruction (execution := model) op allocate) := by
  cases model with
  | classical operations services =>
    have same := BitWord.Selected.operations_eq (execution := .classical operations services)
    change operations = BitWord.model at same
    cases same
    change allowed (BitWord.model.coordinate (BitWord.application op).token)
    rw [BitWord.bitWord_application_coordinate]
    exact selected
  | quantum gates oracles operations services =>
    have same := BitWord.Selected.operations_eq (execution := .quantum gates oracles operations
      services)
    change operations = BitWord.model at same
    cases same
    change allowed (BitWord.model.coordinate (BitWord.application op).token)
    rw [BitWord.bitWord_application_coordinate]
    exact selected

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
