/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Execution.Circuit.Size
import Lean.Elab.Tactic.Omega

/-!
# Exact size of every stored execution constructor

These equations depend only on the complete syntax. They never select a
runtime path, discard an untaken arm, multiply a stored loop body by its
runtime count, or hide the actual unitary tree beneath one leaf.
-/

namespace QuantumAlg.Circuit

noncomputable section

variable {model : ExecutionModel} {pre mid post : RuntimeCtx model.kind}
  {allowAllocation : Bool}

/-- Identity stores one node even though it emits no events. -/
lemma circuit_id_size (ctx : RuntimeCtx model.kind) :
    (id (model := model) (allowAllocation := allowAllocation) ctx).size = 1 := rfl

lemma circuit_classical_size (application : model.classicalOperations.Application pre) :
    (classical (allowAllocation := allowAllocation) application).size = 1 := rfl

lemma circuit_classicalQuery_size (application : model.classicalOracles.Application pre) :
    (classicalQuery (allowAllocation := allowAllocation) application).size = 1 := rfl

/-- A quantum execution node retains every constructor of its inner unitary program. -/
lemma circuit_unitary_size {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} (program : UnitaryCircuit gates oracles ctx.quantumLayout) :
    (unitary (operations := operations) (classicalOracles := services)
      (allowAllocation := allowAllocation) program).size = 1 + program.size := rfl

lemma circuit_measureZ_size {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension)) :
    (measureZ (gates := gates) (oracles := oracles) (operations := operations)
      (classicalOracles := services) (allowAllocation := allowAllocation) wire output).size = 1 :=
  rfl

lemma circuit_retain_size (ctx : RuntimeCtx model.kind) (key : StorageKey)
    (shape : CShape) (fresh : key ∉ ctx.keys) :
    (retain (model := model) ctx key shape fresh).size = 1 := rfl

lemma circuit_prepareZero_size {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    (ctx : RuntimeCtx .quantum) (key : StorageKey) {count : Nat}
    (layout : QuantumLayout count) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx) :
    (prepareZero (gates := gates) (oracles := oracles) (operations := operations)
      (classicalOracles := services) ctx key layout fresh disjoint).size = 1 := rfl

lemma circuit_seq_size (first : Circuit model pre mid allowAllocation)
    (second : Circuit model mid post allowAllocation) :
    (first.seq second).size = 1 + first.size + second.size := rfl

lemma circuit_ifBit_size (input : CInputRef pre .bit)
    (whenTrue whenFalse : Circuit model pre post allowAllocation) :
    (ifBit input whenTrue whenFalse).size = 1 + whenTrue.size + whenFalse.size := rfl

lemma circuit_ifOutcome_size {dimension : ℕ+} (input : CInputRef pre (.finite dimension))
    (target : Fin dimension) (whenEqual whenOther : Circuit model pre post allowAllocation) :
    (ifOutcome input target whenEqual whenOther).size = 1 + whenEqual.size + whenOther.size := rfl

/-- The stored loop body counts once, also when no iteration executes. -/
lemma circuit_iterate_size (count : Nat) (body : Circuit model pre pre allowAllocation) :
    (iterate count body).size = 1 + body.size := rfl

lemma circuit_workspace_size (ctx : RuntimeCtx model.kind) (key : StorageKey)
    (shape : CShape) (fresh : key ∉ ctx.keys)
    (body : Circuit model (ctx.addWorkspace key shape fresh) (ctx.addWorkspace key shape fresh)) :
    (workspace ctx key shape fresh body).size = 1 + body.size := rfl

/-- The placement node contributes even when all original wires are retained. -/
lemma circuit_embed_size {localCtx caller : RuntimeCtx model.kind}
    (placement : ContextEmbedding localCtx caller) (body : Circuit model localCtx localCtx false) :
    (embed (allowAllocation := allowAllocation) placement body).size = 1 + body.size := rfl

/-- A role-preserving grouping contributes exactly one stored syntax node. -/
lemma circuit_quantumLayoutView_size {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    {original viewed : RuntimeCtx .quantum} (view : QuantumLayoutView original viewed)
    (body : Circuit (.quantum gates oracles operations services) viewed viewed false) :
    (quantumLayoutView (allowAllocation := allowAllocation) view body).size = 1 + body.size := rfl

lemma circuit_ownedLayoutView_size {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    {original viewed : RuntimeCtx .quantum} (view : OwnedLayoutView original viewed)
    (body : Circuit (.quantum gates oracles operations services) viewed viewed false) :
    (ownedLayoutView (allowAllocation := allowAllocation) view body).size = 1 + body.size := rfl

/-- Static size adds both classical branches independently of their runtime path. -/
lemma circuit_parallelClassical_size {operations : ClassicalOpModel}
    {leftService rightService parentService : ClassicalOracleModel}
    {left right : RuntimeCtx .classical}
    (join : ClassicalOracleModel.ServiceJoin leftService rightService parentService)
    (separate : RuntimeCtx.StorageDisjoint left right)
    (first : Circuit (.classical operations leftService) left left false)
    (second : Circuit (.classical operations rightService) right right false) :
    (parallelClassical (allowAllocation := allowAllocation) join separate first second).size =
      1 + first.size + second.size := rfl

/-- Static size adds both quantum branches independently of their parallel depth. -/
lemma circuit_parallelQuantum_size {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {leftService rightService parentService : ClassicalOracleModel}
    {left right : RuntimeCtx .quantum}
    (join : ClassicalOracleModel.ServiceJoin leftService rightService parentService)
    (separate : RuntimeCtx.StorageDisjoint left right)
    (first : Circuit (.quantum gates oracles operations leftService) left left false)
    (second : Circuit (.quantum gates oracles operations rightService) right right false) :
    (parallelQuantum (allowAllocation := allowAllocation) join separate first second).size =
      1 + first.size + second.size := rfl

/-- A zero-event circuit still has a nonempty stored construction. -/
lemma circuit_size_pos (code : Circuit model pre post allowAllocation) : 0 < code.size := by
  cases code <;> simp only [size] <;> omega

end

end QuantumAlg.Circuit
