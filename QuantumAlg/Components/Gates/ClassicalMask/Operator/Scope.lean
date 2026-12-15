/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Allocated.Partition
public import QuantumAlg.Components.Gates.ClassicalMask.Selected
public import QuantumAlg.Core.Execution.Circuit.OwnedLayoutView
import all QuantumAlg.Components.Gates.ClassicalMask.Allocated.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Selected
import all QuantumAlg.Core.Execution.Context.OwnedLayoutView
import all QuantumAlg.Core.Base.Tensor.Certified
import all QuantumAlg.Core.Execution.State.Coordinates
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-!
# Complete selected-operator semantics through the actual allocated scope

The existing embed theorem and strict owned-view execution equation transport
the actual selected operator of the fixed parallel tree. All original store
entries, hidden service state, mathematical history and reference correlations
remain in the equation, together with the entire native tree path.

This owner proves the real scope bridge. Identifying its transported operator
with the individual target-wire X mask is a separate physical-placement proof.
No copy, release, resource bound or initial copied-value promise is introduced.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution Execution.ClassicalWorkspace

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

/-- Express the same operator after the strict scope restores the original ordered bank. -/
public def ownedViewOperator {original viewed : RuntimeCtx .quantum}
    (view : OwnedLayoutView original viewed) (operator : UnitaryOperator viewed.register) :
    UnitaryOperator original.register :=
  UnitaryOperator.reindex (Equiv.cast (congrArg Register.Index view.register_eq)).symm operator

private lemma ownedViewOperator_reference {original viewed : RuntimeCtx .quantum}
    (view : OwnedLayoutView original viewed) (operator : UnitaryOperator viewed.register)
    (Reference : Register) :
    UnitaryOperator.reindex (view.referenceBasis Reference).symm
        (UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference)) =
      UnitaryOperator.prodTensor (ownedViewOperator view operator)
        (1 : UnitaryOperator Reference) := by
  apply Subtype.ext
  funext row column
  rfl

private lemma ownedView_selected_record
    {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {original viewed : RuntimeCtx .quantum}
    (view : OwnedLayoutView original viewed)
    (body : Circuit (.quantum gates oracles operations services) viewed viewed false)
    (operator : Store viewed → UnitaryOperator viewed.register)
    (path : Store viewed → body.Path)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (equation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State viewed Reference (services.HiddenState × History)),
      body.execute environment Reference state =
        (state.applyUnitary fun entry => UnitaryOperator.prodTensor (operator entry.1)
          (1 : UnitaryOperator Reference)).mapClassical fun entry =>
            (entry.1, (entry.2.1, (entry.2.2, path entry.1))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State original Reference (services.HiddenState × History)) :
    (Circuit.ownedLayoutView (allowAllocation := false) view body).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (ownedViewOperator view (operator (view.store entry.1)))
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          (entry.1, (entry.2.1, (entry.2.2, path (view.store entry.1)))) := by
  rw [Circuit.execute_ownedLayoutView, equation]
  unfold OwnedLayoutView.join OwnedLayoutView.split
  simp only [ExecutionState.executionState_mapClassical_comp]
  rw [Tree.coordinate_selected_record]
  apply Tree.selected_map_congr state
  · funext entry
    exact ownedViewOperator_reference view _ Reference
  · funext entry
    change (view.store.symm (view.store entry.1),
      (entry.2.1, (entry.2.2, path (view.store entry.1)))) = _
    rw [Equiv.symm_apply_apply]

private def embeddedSelectedOperator {localCtx caller : RuntimeCtx .quantum}
    (tree : Tree localCtx) (placement : ContextEmbedding localCtx caller)
    {oracles : OracleModel} (environment : oracles.Interpretation) (store : Store caller) :
    UnitaryOperator caller.register :=
  Tree.liftSelectedOperator placement
    (Tree.selectedOperator environment tree (placement.store store).1)

private def embeddedSelectedPath {localCtx caller : RuntimeCtx .quantum}
    (tree : Tree localCtx) (placement : ContextEmbedding localCtx caller)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (store : Store caller) : (tree.code oracles operations services).Path :=
  Tree.selectedPath oracles operations tree services (placement.store store).1

/-- The actual fixed correction's selected operator on the complete original physical bank. -/
public def allocatedSelectedOperator {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width))
    (distinct : cells.Distinct) {oracles : OracleModel}
    (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  ownedViewOperator target.sliceView
    (embeddedSelectedOperator (allocatedTree target cells distinct)
      (ContextEmbedding.alongPermutation (allocatedPartition_covers target cells distinct))
      environment (target.sliceView.store store))

/-- Every fixed-arm choice is retained in the actual original correction path. -/
public def allocatedSelectedPath {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width))
    (distinct : cells.Distinct) (oracles : OracleModel) (operations : ClassicalOpModel)
    (services : ClassicalOracleModel) (store : Store ctx) :
    (allocatedCorrection target cells distinct oracles operations services).Path :=
  embeddedSelectedPath (allocatedTree target cells distinct)
    (ContextEmbedding.alongPermutation (allocatedPartition_covers target cells distinct))
    oracles operations services (target.sliceView.store store)

open scoped Classical in
/-- The actual correction scope retains the entire caller state and complete selected path. -/
public lemma allocatedCorrection_execute_selected
    {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width))
    (distinct : cells.Distinct) (oracles : OracleModel) (operations : ClassicalOpModel)
    (services : ClassicalOracleModel)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (allocatedCorrection target cells distinct oracles operations services).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (allocatedSelectedOperator target cells distinct environment.quantum entry.1)
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          (entry.1, (entry.2.1,
            (entry.2.2, allocatedSelectedPath target cells distinct oracles operations
              services entry.1))) := by
  let tree := allocatedTree target cells distinct
  let body : Circuit (.quantum AlgorithmGate.model oracles operations services)
      target.slicedContext target.slicedContext false :=
    .embed (ContextEmbedding.alongPermutation
      (allocatedPartition_covers target cells distinct)) (tree.code oracles operations services)
  let operator : Store target.slicedContext → UnitaryOperator target.slicedContext.register :=
    embeddedSelectedOperator tree
      (ContextEmbedding.alongPermutation (allocatedPartition_covers target cells distinct))
      environment.quantum
  let path : Store target.slicedContext → body.Path :=
    embeddedSelectedPath tree
      (ContextEmbedding.alongPermutation (allocatedPartition_covers target cells distinct))
      oracles operations services
  have embedded (Ref : Register) {Past : Type} [Fintype Past]
      (initial : State target.slicedContext Ref (services.HiddenState × Past)) :
      body.execute environment Ref initial =
        (initial.applyUnitary fun entry => UnitaryOperator.prodTensor (operator entry.1)
          (1 : UnitaryOperator Ref)).mapClassical fun entry =>
            (entry.1, (entry.2.1, (entry.2.2, path entry.1))) :=
    Tree.embed_selected_record
      (ContextEmbedding.alongPermutation (allocatedPartition_covers target cells distinct))
      (tree.code oracles operations services)
      (Tree.selectedOperator environment.quantum tree)
      (Tree.selectedPath oracles operations tree services) environment
      (Tree.parallelMaskTree_execute_selected tree services environment) Ref initial
  refine (ownedView_selected_record target.sliceView body operator path
    environment embedded Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.Gate.ClassicalMask
