/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Context.Embedding
public import QuantumAlg.Core.Execution.Composition.Resources
public import QuantumAlg.Core.Execution.Interpret
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Circuit.Allocation
import all QuantumAlg.Core.Base.Accounting.Context.Embedding.Construction
import all QuantumAlg.Core.Execution.Composition.Laws
import all QuantumAlg.Core.Execution.Circuit.Reference.Frame
import all QuantumAlg.Core.Execution.Context.Embedding.References
import all QuantumAlg.Core.Execution.Context.Permutation.Store
import all QuantumAlg.Core.Execution.Context.Union.Store.Laws

/-!
# Actual allocation-free execution beside one existing lexical workspace

The workspace is already live. Identity key and physical-wire placement leaves
its complete value in a resident frame while the original fixed child runs.
No child syntax is rebuilt and no storage is allocated by this embedding.
The real caller quantum register, hidden service, old history and reference
remain in the same full CQ execution. Lexical creation and pop are separate.
-/

namespace QuantumAlg.ContextEmbedding

/-- The complete actual complement is one workspace cell of the declared shape. -/
@[expose] public def workspaceFrame {kind : ProblemKind} (key : StorageKey) (shape : CShape) :
    RuntimeCtx kind :=
  RuntimeCtx.empty.addWorkspace key shape (by simp [RuntimeCtx.keys])

private lemma workspaceFrame_disjoint {kind : ProblemKind} (ctx : RuntimeCtx kind)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys) :
    RuntimeCtx.StorageDisjoint ctx (workspaceFrame key shape) := by
  constructor
  · apply (RuntimeCtx.keysDisjoint_iff_listDisjoint _ _).mpr
    change List.Disjoint ctx.keys [key]
    exact List.disjoint_singleton.mpr fresh
  · apply (RuntimeCtx.physicallyDisjoint_iff_listDisjoint _ _).mpr
    change List.Disjoint ctx.physicalIdx []
    exact List.disjoint_nil_right _

/-- Place the old context next to its real workspace head using only entry permutation. -/
@[expose] public def workspaceCell {kind : ProblemKind} (ctx : RuntimeCtx kind)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys) :
    ContextEmbedding ctx (ctx.addWorkspace key shape fresh) where
  keys := Function.Embedding.refl _
  physical := Function.Embedding.refl _
  frame := workspaceFrame key shape
  separate := by
    rw [runtimeCtx_relabel_refl]
    exact workspaceFrame_disjoint ctx key shape fresh
  covers := by
    change ((ctx.relabel _ _).entries ++ (workspaceFrame key shape).entries).Perm
      (ctx.addWorkspace key shape fresh).entries
    rw [runtimeCtx_relabel_refl]
    exact List.perm_append_comm

noncomputable section

open Execution

/-- Read the same actual complement cell in the complete caller, without a runtime read opcode. -/
public def frameInput {kind : ProblemKind} {localCtx caller : RuntimeCtx kind}
    (placement : ContextEmbedding localCtx caller) {shape : CShape}
    (input : CInputRef placement.frame shape) : CInputRef caller shape :=
  ContextPermutation.input placement.covers (ContextUnion.inputRight placement.separate input)

/-- Joining keeps precisely the original frame read, jointly with the entire local store. -/
public lemma frameInput_read {kind : ProblemKind} {localCtx caller : RuntimeCtx kind}
    (placement : ContextEmbedding localCtx caller) (localStore : Store localCtx)
    (frameStore : Store placement.frame) {shape : CShape}
    (input : CInputRef placement.frame shape) :
    (placement.store.symm (localStore, frameStore)).read (placement.frameInput input) =
      frameStore.read input := by
  change (ContextPermutation.store placement.covers
    (ContextUnion.join placement.separate
      (ContextRelabeling.storeEquiv placement.keys placement.physical localCtx localStore)
      frameStore)).read _ = _
  rw [frameInput, ContextPermutation.store_read_input, ContextUnion.contextUnion_read_join_right]

/-- Splitting names the same full frame value in every original caller store. -/
public lemma split_frameInput_read {kind : ProblemKind} {localCtx caller : RuntimeCtx kind}
    (placement : ContextEmbedding localCtx caller) (original : Store caller) {shape : CShape}
    (input : CInputRef placement.frame shape) :
    original.read (placement.frameInput input) = (placement.store original).2.read input := by
  have actual := placement.frameInput_read
    (placement.store original).1 (placement.store original).2 input
  simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using actual

/-- The frame's actual head is exactly the caller's actual workspace head, including its slot. -/
lemma workspaceCell_frame_head {kind : ProblemKind} (ctx : RuntimeCtx kind)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys) :
    (workspaceCell ctx key shape fresh).frameInput
      (.storage (CStorageRef.workspaceHead RuntimeCtx.empty key shape
        (by simp [RuntimeCtx.keys]))) =
      .storage (CStorageRef.workspaceHead ctx key shape fresh) := by
  change CInputRef.storage _ = CInputRef.storage _
  apply congrArg CInputRef.storage
  exact CStorageRef.storageRef_eq_of_key _ _ rfl

end

end QuantumAlg.ContextEmbedding

namespace QuantumAlg.Circuit

noncomputable section

open Execution

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}
  (body : Circuit model ctx ctx false)
  (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)

/-- The embedded child retains exactly its original complete path and actual native trace. -/
lemma workspaceCell_eventTrace (path : body.Path) :
    (Circuit.embed (allowAllocation := allowAllocation)
      (ContextEmbedding.workspaceCell ctx key shape fresh) body).eventTrace path =
        body.eventTrace path := rfl

lemma workspaceCell_resourcePool (path : body.Path) :
    (Circuit.embed (allowAllocation := allowAllocation)
      (ContextEmbedding.workspaceCell ctx key shape fresh) body).resourcePool path =
        body.resourcePool path :=
  resourcePool_embed (ContextEmbedding.workspaceCell ctx key shape fresh) body path

lemma workspaceCell_depth (duration : Resource.Event model → Nat) (path : body.Path) :
    (Circuit.embed (allowAllocation := allowAllocation)
      (ContextEmbedding.workspaceCell ctx key shape fresh) body).depth duration path =
        body.depth duration path := rfl

/-- All original live storage and the full workspace encoding remain resident during the child. -/
lemma workspaceCell_peakResidentSpace (path : body.Path) :
    (Circuit.embed (allowAllocation := allowAllocation)
      (ContextEmbedding.workspaceCell ctx key shape fresh) body).peakResidentSpace path =
        SpacePool.ofShape shape + ctx.residentSpace :=
  (peakResidentSpace_embed (ContextEmbedding.workspaceCell ctx key shape fresh) body path).trans
    (RuntimeCtx.residentSpace_addWorkspace ctx key shape fresh)

lemma workspaceCell_peakAuxiliarySpace (path : body.Path) :
    (Circuit.embed (allowAllocation := allowAllocation)
      (ContextEmbedding.workspaceCell ctx key shape fresh) body).peakAuxiliarySpace path =
        SpacePool.ofShape shape + ctx.auxiliarySpace :=
  (peakAuxiliarySpace_embed (ContextEmbedding.workspaceCell ctx key shape fresh) body path).trans
    (RuntimeCtx.auxiliarySpace_addWorkspace ctx key shape fresh)

open scoped Classical in
/-- Exact execution retains the actual complete frame store, every correlation and child path. -/
lemma workspaceCell_execute (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (ctx.addWorkspace key shape fresh) Reference (model.HiddenState × History)) :
    let placement := ContextEmbedding.workspaceCell ctx key shape fresh
    (Circuit.embed (allowAllocation := allowAllocation) placement body).execute environment
      Reference state =
      placement.join
        ((body.execute environment (Register.prod placement.frame.register Reference)
          ((placement.split state).mapClassical (fun record =>
            (record.1, (record.2.2.1, (record.2.1, record.2.2.2)))))).mapClassical
          (fun record =>
            (record.1, (record.2.2.1.1,
              (record.2.1, (record.2.2.1.2, record.2.2.2)))))) :=
  circuit_execute_embed (ContextEmbedding.workspaceCell ctx key shape fresh)
    body (environment := environment) Reference state

open scoped Classical in
/-- The protected workspace, previous history and full reference remain one joint observation. -/
lemma workspaceCell_frameObservation (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (ctx.addWorkspace key shape fresh) Reference (model.HiddenState × History)) :
    let placement := ContextEmbedding.workspaceCell ctx key shape fresh
    ExecutionState.referenceObservation
      (placement.split
        ((Circuit.embed (allowAllocation := allowAllocation) placement body).execute
          environment Reference state))
      (fun record => (record.2.1, record.2.2.2.1)) =
      (placement.split state).referenceObservation
        (fun record => (record.2.1, record.2.2.2)) :=
  execute_embed_frameObservation
    (ContextEmbedding.workspaceCell ctx key shape fresh) body environment Reference state

end

end QuantumAlg.Circuit
