/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Preparation
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Core.Base.Accounting.Context
import Lean.Elab.Tactic.Omega

/-! # The native preparation ledger counts every actually added physical wire -/

namespace QuantumAlg

/-- Every native physical preparation contributes exactly one prepared system. -/
def Resource.Event.isPreparation {model : ExecutionModel} : Resource.Event model → Bool
  | .preparation _ => true
  | _ => false

namespace Circuit

open Execution

private lemma noUnitaryPreparation {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    {size : Nat} {layout : QuantumLayout size}
    (program : UnitaryCircuit gates oracles layout) :
    (program.eventTrace operations services).countP Resource.Event.isPreparation = 0 := by
  apply List.countP_eq_zero.mpr
  intro event present
  cases event with
  | preparation dimension =>
      have absent := UnitaryCircuit.unitaryCircuit_event_count_classical_context
        program operations services (.preparation dimension)
      have selected : (.preparation dimension) ∈
          ResourcePool.ofList (program.eventTrace operations services) := by
        exact present
      have trace : ResourcePool.ofList (program.eventTrace operations services) =
          program.eventCost operations services :=
        UnitaryCircuit.ofList_eventTrace_eq_eventCost program operations services
      have cast := congrArg (fun pool : ResourcePool (.quantum gates oracles operations services) =>
        (.preparation dimension) ∈ pool) trace
      exact False.elim ((Multiset.count_eq_zero.mp absent) (cast.mp selected))
  | gate | oracle | measurement | classicalOperation | classicalQuery =>
      exact Bool.false_ne_true

private lemma prepare_trace_count {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    {size : Nat} (layout : QuantumLayout size) :
    (ZeroPreparation.eventTrace gates oracles layout operations services).countP
      Resource.Event.isPreparation = size := by
  have counts : (ZeroPreparation.eventTrace gates oracles layout operations services).countP
        Resource.Event.isPreparation =
      (ZeroPreparation.eventTrace gates oracles layout operations services).length := by
    apply List.countP_eq_length.mpr
    intro event present
    rw [ZeroPreparation.eventTrace] at present
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp present
    rfl
  exact counts.trans List.length_ofFn

private lemma sum_zero_ofFn {n : Nat} (values : Fin n → Nat)
    (zero : ∀ index, values index = 0) : (List.ofFn values).sum = 0 := by
  have equal : values = fun _ => 0 := funext zero
  rw [equal, List.ofFn_const]
  simp

private lemma countP_classicalLeft {operations : ClassicalOpModel}
    {left right parent : ClassicalOracleModel}
    (join : ClassicalOracleModel.ServiceJoin left right parent)
    (events : List (Resource.Event (.classical operations left))) :
    (events.map (Resource.Event.serviceClassicalLeft join (operations))).countP
      Resource.Event.isPreparation = events.countP Resource.Event.isPreparation := by
  rw [List.countP_map]
  apply List.countP_congr
  intro event _
  cases event <;> (first | rfl | cases ‹Empty›)

private lemma countP_classicalRight {operations : ClassicalOpModel}
    {left right parent : ClassicalOracleModel}
    (join : ClassicalOracleModel.ServiceJoin left right parent)
    (events : List (Resource.Event (.classical operations right))) :
    (events.map (Resource.Event.serviceClassicalRight join (operations))).countP
      Resource.Event.isPreparation = events.countP Resource.Event.isPreparation := by
  rw [List.countP_map]
  apply List.countP_congr
  intro event _
  cases event <;> (first | rfl | cases ‹Empty›)

private lemma countP_quantumLeft {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel}
    {left right parent : ClassicalOracleModel}
    (join : ClassicalOracleModel.ServiceJoin left right parent)
    (events : List (Resource.Event (.quantum gates oracles operations left))) :
    (events.map (Resource.Event.serviceQuantumLeft join gates oracles operations)).countP
      Resource.Event.isPreparation = events.countP Resource.Event.isPreparation := by
  rw [List.countP_map]
  apply List.countP_congr
  intro event _
  cases event <;> rfl

private lemma countP_quantumRight {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel}
    {left right parent : ClassicalOracleModel}
    (join : ClassicalOracleModel.ServiceJoin left right parent)
    (events : List (Resource.Event (.quantum gates oracles operations right))) :
    (events.map (Resource.Event.serviceQuantumRight join gates oracles operations)).countP
      Resource.Event.isPreparation = events.countP Resource.Event.isPreparation := by
  rw [List.countP_map]
  apply List.countP_congr
  intro event _
  cases event <;> rfl

/-- The count of preparations on the actual path is precisely the increase in live systems. -/
lemma systemCount_eq_input_add_preparations {allowAllocation : Bool}
    {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    (code : Circuit model pre post allowAllocation) (path : code.Path) :
    post.systemCount =
      pre.systemCount + (code.eventTrace path).countP Resource.Event.isPreparation := by
  induction code with
  | id | classical | classicalQuery | wordQuery => simp [eventTrace,
      Resource.Event.isPreparation]
  | measureZ => simp [eventTrace, zEvent, Resource.Event.isPreparation]
  | unitary program =>
      rw [eventTrace, noUnitaryPreparation, Nat.add_zero]
  | operandGate application =>
      simp [eventTrace, GateModel.Operands.gateOperands_eventTrace,
        Resource.Event.isPreparation]
  | retain => simp [eventTrace, RuntimeCtx.systemCount]
  | prepareZero ctx key layout fresh separate =>
      rw [eventTrace, prepare_trace_count]
      change (ctx.addOwnedLayout key layout fresh separate).quantumWires.length =
        ctx.quantumWires.length + _
      rw [RuntimeCtx.runtimeCtx_quantumWires_addOwnedLayout, List.length_append,
        QuantumLayout.wires, List.length_ofFn, Nat.add_comm]
  | seq _ _ first second =>
      have left := first path.1
      have right := second path.2
      rw [eventTrace, List.countP_append]
      omega
  | ifBit _ _ _ first second | ifOutcome _ _ _ _ first second =>
      cases path with
      | inl p => exact first p
      | inr p => exact second p
  | iterate count body ih =>
      rw [eventTrace, List.countP_flatten, List.map_ofFn, sum_zero_ofFn, Nat.add_zero]
      intro index
      change (body.eventTrace (path index)).countP Resource.Event.isPreparation = 0
      have actual := ih (path index)
      omega
  | workspace ctx key shape fresh body ih =>
      have actual := ih path
      rw [eventTrace]
      simp only [RuntimeCtx.systemCount, RuntimeCtx.quantumWires_addWorkspace] at actual
      change ctx.quantumWires.length = ctx.quantumWires.length + _
      omega
  | embed placement body ih | quantumLayoutView placement body ih =>
      have zero : (body.eventTrace path).countP Resource.Event.isPreparation = 0 := by
        have actual := ih path
        omega
      simp only [eventTrace, zero, Nat.add_zero]
  | @parallelClassical ops leftService rightService parentService leftCtx rightCtx allowed
      join _ left right leftIH rightIH =>
      have leftCount := leftIH path.1
      have rightCount := rightIH path.2
      simp only [eventTrace, List.countP_append, countP_classicalLeft, countP_classicalRight]
      omega
  | @parallelQuantum gates oracles ops leftService rightService parentService leftCtx rightCtx
      allowed join _ left right leftIH rightIH =>
      have leftCount := leftIH path.1
      have rightCount := rightIH path.2
      simp only [eventTrace, List.countP_append, countP_quantumLeft, countP_quantumRight]
      omega

end Circuit

end QuantumAlg
