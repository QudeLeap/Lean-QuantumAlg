/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Semantics
public import QuantumAlg.Core.Execution.Context.Embedding
import all QuantumAlg.Components.Gates.ClassicalMask.Semantics
import all QuantumAlg.Core.Base.Tensor.Reference
import all QuantumAlg.Core.Execution.Composition.Laws
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Local.Marginals
import all QuantumAlg.Core.Execution.State.Coordinates

/-!
# Exact selected operators and complete records of parallel mask trees

The operators and paths here describe the one stored circuit. They never feed
back into its construction. A physical child is lifted by its existing exact
context embedding, with identity on its complete complement. Every selected
record retains the original Store, persistent hidden state and full history.
-/

namespace QuantumAlg.Gate.ClassicalMask.Tree

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

private def liftSelectedOperator {localCtx caller : RuntimeCtx .quantum}
    (placement : ContextEmbedding localCtx caller) (operator : UnitaryOperator localCtx.register) :
    UnitaryOperator caller.register :=
  UnitaryOperator.reindex placement.basis.symm
    (UnitaryOperator.prodTensor operator (1 : UnitaryOperator placement.frame.register))

/-- The exact operator of the existing selected native arms, on the complete physical bank. -/
public def selectedOperator {oracles : OracleModel} (environment : oracles.Interpretation) :
    {ctx : RuntimeCtx .quantum} → Tree ctx → Store ctx → UnitaryOperator ctx.register
  | _, .empty _, _ => 1
  | ctx, .leaf input wire qubit, store =>
      (if input.isSet store then
        Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp wire qubit
        else UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout).matrix
          environment
  | _, @Tree.pair left right separate first second, store =>
      let leftPlacement := ContextEmbedding.alongUnion left right separate
      let rightPlacement := ContextEmbedding.alongUnionRight left right separate
      liftSelectedOperator rightPlacement
          (selectedOperator environment second (rightPlacement.store store).1) *
        liftSelectedOperator leftPlacement
          (selectedOperator environment first (leftPlacement.store store).1)

/-- The selected native one-qubit operator on the same partition, in caller coordinates. -/
def selectedOperatorWith {oracles : OracleModel} (gate : UnitaryOperator (Qubits 1))
    (environment : oracles.Interpretation) :
    {ctx : RuntimeCtx .quantum} → Tree ctx → Store ctx → UnitaryOperator ctx.register
  | _, .empty _, _ => 1
  | ctx, .leaf input wire qubit, store =>
      (if input.isSet store then
        Gate.singleQubitAt ctx.quantumLayout oracles gate wire qubit
        else UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout).matrix
          environment
  | _, @Tree.pair left right separate first second, store =>
      let leftPlacement := ContextEmbedding.alongUnion left right separate
      let rightPlacement := ContextEmbedding.alongUnionRight left right separate
      liftSelectedOperator rightPlacement
          (selectedOperatorWith gate environment second (rightPlacement.store store).1) *
        liftSelectedOperator leftPlacement
          (selectedOperatorWith gate environment first (leftPlacement.store store).1)

/-- The original fixed X selection is the generic native action with the X matrix. -/
lemma selectedOperatorWith_x {oracles : OracleModel} (environment : oracles.Interpretation)
    {ctx : RuntimeCtx .quantum} (tree : Tree ctx) (store : Store ctx) :
    selectedOperatorWith Gate.XOp environment tree store = selectedOperator environment tree
      store := by
  induction tree with
  | empty _ => rfl
  | leaf _ _ _ => rfl
  | pair separate first second firstEq secondEq =>
    simp only [selectedOperatorWith, selectedOperator, firstEq, secondEq]

/-- The complete finite path selected by the unchanged actual stored control bits. -/
public def selectedPath (oracles : OracleModel) (operations : ClassicalOpModel) :
    {ctx : RuntimeCtx .quantum} → (tree : Tree ctx) → (services : ClassicalOracleModel) →
      Store ctx → (tree.code oracles operations services).Path
  | _, .empty _, _, _ => ()
  | _, .leaf input wire qubit, services, store =>
      input.selectedPath wire qubit oracles operations services store
  | _, @Tree.pair left right separate first second, services, store =>
      (selectedPath oracles operations first services
          ((ContextEmbedding.alongUnion left right separate).store store).1,
        selectedPath oracles operations second .empty
          ((ContextEmbedding.alongUnionRight left right separate).store store).1)

private lemma liftSelectedOperator_reference {localCtx caller : RuntimeCtx .quantum}
    (placement : ContextEmbedding localCtx caller) (operator : UnitaryOperator localCtx.register)
    (Reference : Register) :
    UnitaryOperator.reindex (placement.referenceBasis Reference).symm
        (UnitaryOperator.prodTensor operator
          (1 : UnitaryOperator (Register.prod placement.frame.register Reference))) =
      UnitaryOperator.prodTensor (liftSelectedOperator placement operator)
        (1 : UnitaryOperator Reference) := by
  apply Subtype.ext
  funext row column
  change operator (placement.basis row.1).1 (placement.basis column.1).1 *
      (if ((placement.basis row.1).2, row.2) =
        ((placement.basis column.1).2, column.2) then 1 else 0) =
    (operator (placement.basis row.1).1 (placement.basis column.1).1 *
      (if (placement.basis row.1).2 = (placement.basis column.1).2 then 1 else 0)) *
        (if row.2 = column.2 then 1 else 0)
  by_cases frameSame : (placement.basis row.1).2 = (placement.basis column.1).2 <;>
    by_cases referenceSame : row.2 = column.2 <;> simp [frameSame, referenceSame]

private lemma reindex_selected_back {C : Type} [Fintype C] {R S : Register}
    (state : ExecutionState C R) (basis : R.Index ≃ S.Index)
    (operator : C → UnitaryOperator S) :
    ((state.reindex basis).applyUnitary operator).reindex basis.symm =
      state.applyUnitary (fun entry => UnitaryOperator.reindex basis.symm (operator entry)) := by
  apply ExecutionState.ext
  intro entry
  change (DensityOperator.applyUnitary (operator entry)
    ((state.block entry).reindex basis)).reindex basis.symm = _
  rw [DensityOperator.applyUnitary_reindex]
  congr 1
  apply DensityOperator.ext
  ext row column
  simp only [DensityOperator.reindex_entry, Equiv.symm_symm, Equiv.symm_apply_apply]

private lemma coordinate_selected_record {C D E : Type}
    [Fintype C] [Fintype D] [Fintype E] {R S : Register}
    {middle : DecidableEq D} {last : DecidableEq E}
    (state : ExecutionState C R) (basis : R.Index ≃ S.Index) (labels : C → D)
    (operator : D → UnitaryOperator S) (record : D → E) :
    (@ExecutionState.mapClassical D E _ _ S last
      (((@ExecutionState.mapClassical C D _ _ R middle state labels).reindex
        basis).applyUnitary operator) record).reindex basis.symm =
      @ExecutionState.mapClassical C E _ _ R last
        (state.applyUnitary fun entry =>
          UnitaryOperator.reindex basis.symm (operator (labels entry))) (record ∘ labels) := by
  let := middle
  let := last
  rw [← ExecutionState.coordinate_reindex_mapClassical, reindex_selected_back,
    ExecutionState.applyUnitary_mapClassical,
    ExecutionState.executionState_mapClassical_comp]

private lemma selected_map_congr {C D : Type} [Fintype C] [Fintype D] {R : Register}
    {leftDecision rightDecision : DecidableEq D} (state : ExecutionState C R)
    {first second : C → UnitaryOperator R} {leftRecord rightRecord : C → D}
    (operators : first = second) (records : leftRecord = rightRecord) :
    @ExecutionState.mapClassical C D _ _ R leftDecision (state.applyUnitary first) leftRecord =
      @ExecutionState.mapClassical C D _ _ R rightDecision
        (state.applyUnitary second) rightRecord := by
  cases operators
  exact ExecutionState.executionState_mapClassical_congr _ records

private lemma embed_selected_record
    {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {localCtx caller : RuntimeCtx .quantum}
    (placement : ContextEmbedding localCtx caller)
    (body : Circuit (.quantum gates oracles operations services) localCtx localCtx false)
    (operator : Store localCtx → UnitaryOperator localCtx.register)
    (path : Store localCtx → body.Path)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (equation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State localCtx Reference (services.HiddenState × History)),
      body.execute environment Reference state =
        (state.applyUnitary fun entry => UnitaryOperator.prodTensor (operator entry.1)
          (1 : UnitaryOperator Reference)).mapClassical fun entry =>
            (entry.1, (entry.2.1, (entry.2.2, path entry.1))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference (services.HiddenState × History)) :
    (Circuit.embed (allowAllocation := false) placement body).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (liftSelectedOperator placement (operator (placement.store entry.1).1))
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          (entry.1, (entry.2.1, (entry.2.2, path (placement.store entry.1).1))) := by
  rw [Circuit.circuit_execute_embed, equation]
  unfold ContextEmbedding.join ContextEmbedding.split
  simp only [ExecutionState.coordinate_reindex_mapClassical,
    ExecutionState.executionState_mapClassical_comp]
  rw [coordinate_selected_record]
  apply selected_map_congr state
  · funext entry
    exact liftSelectedOperator_reference placement _ Reference
  · funext entry
    change (placement.store.symm (placement.store entry.1),
        (entry.2.1, (entry.2.2, path (placement.store entry.1).1))) = _
    rw [Equiv.symm_apply_apply]

private lemma selected_reference_product {Local Reference : Register}
    (second first : UnitaryOperator Local) :
    UnitaryOperator.prodTensor second (1 : UnitaryOperator Reference) *
        UnitaryOperator.prodTensor first (1 : UnitaryOperator Reference) =
      UnitaryOperator.prodTensor (second * first) (1 : UnitaryOperator Reference) := by
  apply Subtype.ext
  change (UnitaryOperator.prodTensor second (1 : UnitaryOperator Reference) :
      HilbertOperator (Register.prod Local Reference)) *
    (UnitaryOperator.prodTensor first (1 : UnitaryOperator Reference) :
      HilbertOperator (Register.prod Local Reference)) = _
  rw [unitaryOperator_prodTensor_identity, unitaryOperator_prodTensor_identity,
    unitaryOperator_prodTensor_identity, HilbertOperator.kronecker_identity_mul]
  rfl

open scoped Classical in
/-- Every finite mask tree applies its actual full-bank operator and returns its exact full path.
The original Store, persistent hidden state, arbitrary Reference and history are all retained. -/
public lemma parallelMaskTree_execute_selected
    {oracles : OracleModel} {operations : ClassicalOpModel} {ctx : RuntimeCtx .quantum}
    (tree : Tree ctx) :
    ∀ (services : ClassicalOracleModel)
      (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
        services).Environment) (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      (tree.code oracles operations services).execute environment Reference state =
        (state.applyUnitary fun entry => UnitaryOperator.prodTensor
          (selectedOperator environment.quantum tree entry.1)
          (1 : UnitaryOperator Reference)).mapClassical fun entry =>
            (entry.1, (entry.2.1,
              (entry.2.2, selectedPath oracles operations tree services entry.1))) := by
  induction tree with
  | empty ctx =>
      intro services environment Reference History historyFinite state
      rw [empty_execute]
      have tensorIdentity : UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register)
          (1 : UnitaryOperator Reference) = 1 := by
        apply Subtype.ext
        rw [unitaryOperator_prodTensor_identity]
        change Matrix.kroneckerMap (fun x y : ℂ => x * y)
          (1 : HilbertOperator ctx.register) (1 : HilbertOperator Reference) = 1
        exact Matrix.one_kronecker_one
      have unchanged : state.applyUnitary (fun entry => UnitaryOperator.prodTensor
          (selectedOperator environment.quantum (.empty ctx) entry.1)
          (1 : UnitaryOperator Reference)) = state := by
        apply ExecutionState.ext
        intro entry
        change DensityOperator.applyUnitary (UnitaryOperator.prodTensor 1 1)
          (state.block entry) = state.block entry
        rw [tensorIdentity]
        exact DensityOperator.applyUnitary_one (state.block entry)
      rw [unchanged]
      exact ExecutionState.executionState_mapClassical_congr state rfl
  | leaf input wire qubit =>
      intro services environment Reference History historyFinite state
      refine (leaf_execute input wire qubit environment state).trans ?_
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | @pair left right separate first second firstIH secondIH =>
      intro services environment Reference History historyFinite state
      have firstEmbedded (Ref : Register) {Past : Type} [Fintype Past]
          (initial : State (left.disjointUnion right separate) Ref
            (services.HiddenState × Past)) :=
        embed_selected_record (ContextEmbedding.alongUnion left right separate)
          (first.code oracles operations services)
          (selectedOperator environment.quantum first)
          (selectedPath oracles operations first services) environment
          (firstIH services environment) Ref initial
      have secondEmbedded (Ref : Register) {Past : Type} [Fintype Past]
          (initial : State (left.disjointUnion right separate) Ref
            (ClassicalOracleModel.empty.HiddenState × Past)) :=
        embed_selected_record (ContextEmbedding.alongUnionRight left right separate)
          (second.code oracles operations .empty)
          (selectedOperator environment.quantum second)
          (selectedPath oracles operations second .empty)
          ⟨environment.quantum, ()⟩ (secondIH .empty ⟨environment.quantum, ()⟩) Ref initial
      refine (pair_execute separate first second environment Reference state).trans ?_
      simp only [ClassicalOracleModel.ServiceJoin.interpretationLeft,
        ClassicalOracleModel.ServiceJoin.interpretationRight]
      rw [firstEmbedded, secondEmbedded]
      simp only [serviceInputLeft, serviceInputRight, serviceOutputLeft, serviceOutputRight,
        ExecutionState.applyUnitary_mapClassical,
        ExecutionState.executionState_mapClassical_comp,
        ExecutionState.executionState_applyUnitary_comp, selected_reference_product]
      apply ExecutionState.executionState_mapClassical_congr
      rfl

end

end QuantumAlg.Gate.ClassicalMask.Tree
