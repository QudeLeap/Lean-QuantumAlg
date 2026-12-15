/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Trace.Composition
import all QuantumAlg.Core.Execution.Quantum.Gate.Operands.Execution
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Base.Depth.WeightedCost
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting

/-! # Fixed single-pass stages charge each actual native classical instruction at most once -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

private def operationWeight {model : ExecutionModel} : Resource.Event model → Nat
  | .classicalOperation _ => 1
  | _ => 0

private def operationWork {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {allocate : Bool} (code : Circuit model pre post allocate) (path : code.Path) : Nat :=
  ResourcePool.weightedCount operationWeight (code.resourcePool path)

private lemma operationWork_seq {model : ExecutionModel} {pre mid post : RuntimeCtx model.kind}
    {allocate : Bool} (first : Circuit model pre mid allocate) (second : Circuit model mid post
      allocate) (path : (first.seq second).Path) :
    operationWork (first.seq second) path = operationWork first path.1 +
      operationWork second path.2 := by
  unfold operationWork Circuit.resourcePool
  change ResourcePool.weightedCount operationWeight
    (ResourcePool.ofList (first.eventTrace path.1 ++ second.eventTrace path.2)) = _
  rw [ResourcePool.ofList_append, ResourcePool.weightedCount_add]

private def SinglePass {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {allocate : Bool} (code : Circuit model pre post allocate) : Prop :=
  match code with
  | .seq first next => SinglePass first ∧ SinglePass next
  | .ifBit _ yes no => SinglePass yes ∧ SinglePass no
  | .ifOutcome _ _ yes no => SinglePass yes ∧ SinglePass no
  | .iterate _ _ => False
  | .workspace _ _ _ _ body => SinglePass body
  | .embed _ body => SinglePass body
  | .quantumLayoutView _ body => SinglePass body
  | .parallelClassical _ _ first second => SinglePass first ∧ SinglePass second
  | .parallelQuantum _ _ first second => SinglePass first ∧ SinglePass second
  | _ => True

private lemma noOperationWork_of_count_zero {model : ExecutionModel} (pool : ResourcePool model)
    (none : ∀ coord, ResourcePool.count (.classicalOperation coord) pool = 0) :
    ResourcePool.weightedCount operationWeight pool = 0 := by
  apply ResourcePool.weightedCount_eq_zero_of_mem
  intro event present
  cases event with
  | classicalOperation coordinate =>
    have positive : 0 < ResourcePool.count (.classicalOperation coordinate) pool :=
      Multiset.count_pos.mpr present
    exact (Nat.ne_of_gt positive (none coordinate)).elim
  | _ => rfl

private lemma emptyOperationWork {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {allocate : Bool} (code : Circuit model pre post allocate) (path : code.Path)
    (none : ∀ charge ∈ code.eventTrace path, operationWeight charge = 0) :
    operationWork code path = 0 :=
  ResourcePool.weightedCount_eq_zero_of_mem operationWeight (code.resourcePool path) none

private lemma operationWork_le_size {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {allocate : Bool} (code : Circuit model pre post allocate) (single : SinglePass code)
    (path : code.Path) : operationWork code path ≤ code.size := by
  induction code with
  | id | classical | classicalQuery | wordQuery | measureZ | retain =>
    simp [operationWork, Circuit.resourcePool, Circuit.eventTrace, operationWeight,
      Circuit.size, Circuit.zEvent]
  | operandGate =>
    simp only [operationWork, Circuit.resourcePool, Circuit.eventTrace,
      GateModel.Operands.gateOperands_eventTrace, ResourcePool.weightedCount_ofList,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, operationWeight, Nat.add_zero]
    exact Nat.zero_le _
  | @unitary gates oracles ctx operations services allocation program =>
    have zero : operationWork (.unitary program) path = 0 := by
      apply noOperationWork_of_count_zero
      intro coordinate
      let count := ResourcePool.count (Resource.Event.classicalOperation (model :=
        .quantum gates oracles operations services) coordinate)
      exact (congrArg count (program.ofList_eventTrace_eq_eventCost operations services)).trans
        (program.unitaryCircuit_event_count_classical_context operations services
          (.classicalOperation coordinate))
    rw [zero]
    exact Nat.zero_le _
  | prepareZero ctx key layout fresh disjoint =>
    have zero : operationWork (.prepareZero ctx key layout fresh disjoint) path = 0 := by
      apply emptyOperationWork
      intro charge member
      obtain ⟨wire, same⟩ := List.mem_ofFn.mp member
      rw [← same]
      rfl
    rw [zero]
    exact Nat.zero_le _
  | seq first second left right =>
    rw [operationWork_seq, Circuit.circuit_seq_size]
    exact (Nat.add_le_add (left single.1 path.1) (right single.2 path.2)).trans (by omega)
  | ifBit input yes no left right =>
    cases path with
    | inl chosen =>
      exact (left single.1 chosen).trans (by rw [Circuit.circuit_ifBit_size]; omega)
    | inr chosen =>
      exact (right single.2 chosen).trans (by rw [Circuit.circuit_ifBit_size]; omega)
  | ifOutcome input value yes no left right =>
    cases path with
    | inl chosen =>
      exact (left single.1 chosen).trans (by rw [Circuit.circuit_ifOutcome_size]; omega)
    | inr chosen =>
      exact (right single.2 chosen).trans (by rw [Circuit.circuit_ifOutcome_size]; omega)
  | iterate amount body ih => exact False.elim single
  | workspace ctx key shape fresh body ih =>
    exact (ih single path).trans (Nat.le_add_left _ _)
  | embed move body ih =>
    exact (ih single path).trans (Nat.le_add_left _ _)
  | quantumLayoutView view body ih =>
    exact (ih single path).trans (Nat.le_add_left _ _)
  | @parallelClassical operations leftService rightService parentService leftCtx rightCtx
      allocation join separates first second left right =>
    let leftRoute := Resource.Event.serviceClassicalLeft join operations
    let rightRoute := Resource.Event.serviceClassicalRight join operations
    have leftWeight : operationWeight ∘ leftRoute = @operationWeight _ := by
      funext charge
      cases charge with
      | classicalOperation | classicalQuery => rfl
      | gate impossible | oracle impossible | preparation impossible | measurement impossible =>
        exact nomatch impossible
    have rightWeight : operationWeight ∘ rightRoute = @operationWeight _ := by
      funext charge
      cases charge with
      | classicalOperation | classicalQuery => rfl
      | gate impossible | oracle impossible | preparation impossible | measurement impossible =>
        exact nomatch impossible
    have folded := Nat.add_le_add (left single.1 path.1) (right single.2 path.2)
    have total : operationWork first path.1 + operationWork second path.2 ≤
        1 + first.size + second.size := folded.trans (by omega)
    simp only [operationWork, Circuit.resourcePool, Circuit.eventTrace,
      ResourcePool.weightedCount_ofList, List.map_append, List.sum_append]
    change (((first.eventTrace path.1).map leftRoute).map operationWeight).sum +
      (((second.eventTrace path.2).map rightRoute).map operationWeight).sum ≤
        1 + first.size + second.size
    rw [List.map_map, List.map_map, leftWeight, rightWeight]
    simpa only [operationWork, Circuit.resourcePool, ResourcePool.weightedCount_ofList] using total
  | @parallelQuantum gates oracles operations leftService rightService parentService leftCtx
      rightCtx allocation join separates first second left right =>
    let leftRoute := Resource.Event.serviceQuantumLeft join gates oracles operations
    let rightRoute := Resource.Event.serviceQuantumRight join gates oracles operations
    have leftWeight : operationWeight ∘ leftRoute = @operationWeight _ := by
      funext charge
      cases charge <;> rfl
    have rightWeight : operationWeight ∘ rightRoute = @operationWeight _ := by
      funext charge
      cases charge <;> rfl
    have folded := Nat.add_le_add (left single.1 path.1) (right single.2 path.2)
    have total : operationWork first path.1 + operationWork second path.2 ≤
        1 + first.size + second.size := folded.trans (by omega)
    simp only [operationWork, Circuit.resourcePool, Circuit.eventTrace,
      ResourcePool.weightedCount_ofList, List.map_append, List.sum_append]
    change (((first.eventTrace path.1).map leftRoute).map operationWeight).sum +
      (((second.eventTrace path.2).map rightRoute).map operationWeight).sum ≤
        1 + first.size + second.size
    rw [List.map_map, List.map_map, leftWeight, rightWeight]
    simpa only [operationWork, Circuit.resourcePool, ResourcePool.weightedCount_ofList] using total

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
