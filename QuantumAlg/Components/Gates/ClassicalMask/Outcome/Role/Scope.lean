/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Role.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Scope
import all QuantumAlg.Core.Execution.Circuit.LayoutView
import all QuantumAlg.Core.Execution.Context.Layout.View

/-! # Actual correction through a view preserving all wire roles -/

namespace QuantumAlg.Gate.ClassicalMask

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

private def roleViewOperator {original viewed : RuntimeCtx .quantum}
    (view : QuantumLayoutView original viewed) (operator : UnitaryOperator viewed.register) :
    UnitaryOperator original.register :=
  UnitaryOperator.reindex (Equiv.cast (congrArg Register.Index view.register_eq)).symm operator

private lemma roleViewOperator_reference {original viewed : RuntimeCtx .quantum}
    (view : QuantumLayoutView original viewed) (operator : UnitaryOperator viewed.register)
    (Reference : Register) :
    UnitaryOperator.reindex (view.referenceBasis Reference).symm
        (UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference)) =
      UnitaryOperator.prodTensor (roleViewOperator view operator)
        (1 : UnitaryOperator Reference) := by
  apply Subtype.ext
  funext row column
  rfl

private lemma roleView_selected_record
    {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {original viewed : RuntimeCtx .quantum}
    {allowAllocation : Bool} (view : QuantumLayoutView original viewed)
    (body : Circuit (.quantum gates oracles operations services) viewed viewed false)
    (operator : Store viewed → UnitaryOperator viewed.register) (path : Store viewed → body.Path)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (equation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State viewed Reference (services.HiddenState × History)),
      body.execute environment Reference state =
        (state.applyUnitary fun entry => UnitaryOperator.prodTensor (operator entry.1)
          (1 : UnitaryOperator Reference)).mapClassical fun entry =>
            (entry.1, (entry.2.1, (entry.2.2, path entry.1))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State original Reference (services.HiddenState × History)) :
    (Circuit.quantumLayoutView (allowAllocation := allowAllocation) view body).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (roleViewOperator view (operator (view.store entry.1)))
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          (entry.1, (entry.2.1, (entry.2.2, path (view.store entry.1)))) := by
  rw [Circuit.execute_quantumLayoutView, equation]
  unfold QuantumLayoutView.join QuantumLayoutView.split
  simp only [ExecutionState.executionState_mapClassical_comp]
  rw [Tree.coordinate_selected_record]
  apply Tree.selected_map_congr state
  · funext entry
    exact roleViewOperator_reference view _ Reference
  · funext entry
    change (view.store.symm (view.store entry.1),
      (entry.2.1, (entry.2.2, path (view.store entry.1)))) = _
    rw [Equiv.symm_apply_apply]

variable {ctx : RuntimeCtx .quantum} {width : Nat}
  (wires : Fin width ↪ Fin ctx.systemCount)
  (qubits : ∀ i, (ctx.quantumLayout.wire (wires i)).dimension = 2)
  (outputs : Fin width → CWriteRef ctx (.finite 2))
  (distinct : Function.Injective (fun i => (outputs i).key))

/-- The chosen tree operator is transported back to the original physical bank. -/
def roleSelectedOperator {oracles : OracleModel} (environment : oracles.Interpretation)
    (store : Store ctx) : UnitaryOperator ctx.register :=
  roleViewOperator (QuantumLayoutView.atomize ctx)
    (embeddedSelectedOperator (roleTree wires qubits outputs distinct)
      (ContextEmbedding.alongPermutation (rolePartition_covers wires qubits outputs distinct))
      environment ((QuantumLayoutView.atomize ctx).store store))

/-- Each fixed correction retains the actual branch for its supplied outcome cell. -/
def roleSelectedPath (oracles : OracleModel) (operations : ClassicalOpModel)
    (services : ClassicalOracleModel) (store : Store ctx) :
    (roleCorrection (allowAllocation := false) wires qubits outputs distinct
      oracles operations services).Path :=
  embeddedSelectedPath (roleTree wires qubits outputs distinct)
    (ContextEmbedding.alongPermutation (rolePartition_covers wires qubits outputs distinct))
    oracles operations services ((QuantumLayoutView.atomize ctx).store store)

/-- The real role-preserving correction returns the full selected path and caller record. -/
lemma roleCorrection_execute_selected {allowAllocation : Bool}
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (roleCorrection (allowAllocation := allowAllocation) wires qubits outputs distinct
      oracles operations services).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (roleSelectedOperator wires qubits outputs distinct environment.quantum entry.1)
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          (entry.1, (entry.2.1, (entry.2.2,
            roleSelectedPath wires qubits outputs distinct oracles operations services
              entry.1))) := by
  let tree := roleTree wires qubits outputs distinct
  let view := QuantumLayoutView.atomize ctx
  let treeContext : {localCtx : RuntimeCtx .quantum} → Tree localCtx → RuntimeCtx .quantum :=
    fun {localCtx} _ => localCtx
  let placement : ContextEmbedding (treeContext tree) (QuantumLayoutView.atomizedContext ctx) :=
    ContextEmbedding.alongPermutation (rolePartition_covers wires qubits outputs distinct)
  let body : Circuit (.quantum AlgorithmGate.model oracles operations services)
      (QuantumLayoutView.atomizedContext ctx) (QuantumLayoutView.atomizedContext ctx) false :=
    .embed placement (tree.code oracles operations services)
  let operator := embeddedSelectedOperator tree placement environment.quantum
  let path : Store (QuantumLayoutView.atomizedContext ctx) → body.Path :=
    embeddedSelectedPath tree placement oracles operations services
  have embedded (Ref : Register) {Past : Type} [Fintype Past]
      (initial : State (QuantumLayoutView.atomizedContext ctx) Ref (services.HiddenState × Past)) :
      body.execute environment Ref initial =
        (initial.applyUnitary fun entry => UnitaryOperator.prodTensor (operator entry.1)
          (1 : UnitaryOperator Ref)).mapClassical fun entry =>
            (entry.1, (entry.2.1, (entry.2.2, path entry.1))) :=
    Tree.embed_selected_record placement (tree.code oracles operations services)
      (Tree.selectedOperator environment.quantum tree)
      (Tree.selectedPath oracles operations tree services) environment
      (Tree.parallelMaskTree_execute_selected tree services environment) Ref initial
  refine (roleView_selected_record (allowAllocation := allowAllocation) view body operator path
    environment embedded Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.Gate.ClassicalMask
