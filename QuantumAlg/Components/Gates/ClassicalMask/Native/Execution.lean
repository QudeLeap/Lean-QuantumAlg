/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Parallel
public import QuantumAlg.Components.Gates.ClassicalMask.Selector.Native
public import QuantumAlg.Components.Gates.ClassicalMask.Selected
public import QuantumAlg.Components.Gates.ClassicalMask.Native.Resources
import all QuantumAlg.Components.Gates.ClassicalMask.Parallel
import all QuantumAlg.Components.Gates.ClassicalMask.Selector.Native
import all QuantumAlg.Components.Gates.ClassicalMask.Selected
import all QuantumAlg.Components.Gates.ClassicalMask.Native.Resources

/-!
# Complete selected execution of source-fixed native feedback trees

Every tree uses its existing physical partition and actual stored operands.
The fixed operator's full complex matrix, including phase, acts on every
classical block. Complete complements, Store fibers, service state, prior
history, all selected paths and arbitrary quantum references are retained.
-/

namespace QuantumAlg.Gate.ClassicalMask.Tree

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

/-- The exact operator of the existing selected native arms, on the complete physical bank. -/
public def nativeSelectedOperator (operator : UnitaryOperator (Qubits 1))
    {oracles : OracleModel} (environment : oracles.Interpretation) :
    {ctx : RuntimeCtx .quantum} → Tree ctx → Store ctx → UnitaryOperator ctx.register
  | _, .empty _, _ => 1
  | ctx, .leaf input wire qubit, store =>
      (if input.isSet store then
        Gate.singleQubitAt ctx.quantumLayout oracles operator wire qubit
        else UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout).matrix
          environment
  | _, @Tree.pair left right separate first second, store =>
      let leftPlacement := ContextEmbedding.alongUnion left right separate
      let rightPlacement := ContextEmbedding.alongUnionRight left right separate
      liftSelectedOperator rightPlacement
          (nativeSelectedOperator operator environment second (rightPlacement.store store).1) *
        liftSelectedOperator leftPlacement
          (nativeSelectedOperator operator environment first (leftPlacement.store store).1)

/-- The complete finite path selected by the unchanged actual stored control bits. -/
public def nativeSelectedPath (operator : UnitaryOperator (Qubits 1))
    (oracles : OracleModel) (operations : ClassicalOpModel) :
    {ctx : RuntimeCtx .quantum} → (tree : Tree ctx) → (services : ClassicalOracleModel) →
      Store ctx → (tree.nativeCode operator oracles operations services).Path
  | _, .empty _, _, _ => ()
  | _, .leaf input wire qubit, services, store =>
      input.nativeSelectedPath operator wire qubit oracles operations services store
  | _, @Tree.pair left right separate first second, services, store =>
      (nativeSelectedPath operator oracles operations first services
          ((ContextEmbedding.alongUnion left right separate).store store).1,
        nativeSelectedPath operator oracles operations second .empty
          ((ContextEmbedding.alongUnionRight left right separate).store store).1)

variable {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx left right : RuntimeCtx .quantum}

open scoped Classical in
/-- Empty syntax keeps every complete value and appends precisely its unique unit path. -/
lemma native_empty_execute (operator : UnitaryOperator (Qubits 1))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    ((Tree.empty ctx).nativeCode operator oracles operations services).execute
        environment Reference state =
      state.mapClassical (fun entry => (entry.1, (entry.2.1, (entry.2.2, ())))) :=
  Circuit.execute_id environment state

open scoped Classical in
/-- One real stored operand controls its fixed native gate/identity on each full reference block. -/
lemma native_leaf_execute (operator : UnitaryOperator (Qubits 1))
    (input : Selector ctx) (wire : Fin ctx.systemCount)
    (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    ((Tree.leaf input wire qubit).nativeCode operator oracles operations services).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((if input.isSet entry.1 then
          Gate.singleQubitAt ctx.quantumLayout oracles operator wire qubit
          else UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout).matrix
            environment.quantum) (1 : UnitaryOperator Reference)).mapClassical
        (fun entry => (entry.1, (entry.2.1,
          (entry.2.2, input.nativeSelectedPath operator wire qubit
            oracles operations services entry.1)))) :=
  input.native_execute operator wire qubit environment state

open scoped Classical in
/-- Both disjoint children preserve complete complements and rejoin their real full paths. -/
lemma native_pair_execute (operator : UnitaryOperator (Qubits 1))
    (separate : RuntimeCtx.StorageDisjoint left right)
    (first : Tree left) (second : Tree right)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State (left.disjointUnion right separate) Reference
      (services.HiddenState × History)) :
    ((Tree.pair separate first second).nativeCode operator oracles operations services).execute
        environment Reference state =
      let join := ClassicalOracleModel.ServiceJoin.rightEmpty services
      let afterLeft := serviceOutputLeft join
        ((Circuit.embed (allowAllocation := false)
          (ContextEmbedding.alongUnion left right separate)
          (first.nativeCode operator oracles operations services)).execute
            ⟨environment.quantum, join.interpretationLeft environment.classical⟩ Reference
            (serviceInputLeft join state))
      let afterRight := serviceOutputRight join
        ((Circuit.embed (allowAllocation := false)
          (ContextEmbedding.alongUnionRight left right separate)
          (second.nativeCode operator oracles operations .empty)).execute
            ⟨environment.quantum, join.interpretationRight environment.classical⟩ Reference
            (serviceInputRight join afterLeft))
      afterRight.mapClassical (fun record =>
        (record.1, (record.2.1, (record.2.2.1.1, (record.2.2.1.2, record.2.2.2))))) :=
  Circuit.circuit_execute_parallelQuantum (.rightEmpty services) separate
    (first.nativeCode operator oracles operations services)
    (second.nativeCode operator oracles operations .empty) Reference state

open scoped Classical in
/-- The complete tree retains the actual subnormalized input mass for any service and history. -/
public lemma native_execute_mass (operator : UnitaryOperator (Qubits 1)) (tree : Tree ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    ((tree.nativeCode operator oracles operations services).execute
        environment Reference state).mass =
      state.mass :=
  Circuit.execute_mass _ environment Reference state

open scoped Classical in
/-- Every finite mask tree applies its actual full-bank operator and returns its exact full path.
The original Store, persistent hidden state, arbitrary Reference and history are all retained. -/
public lemma nativeTree_execute_selected
    (operator : UnitaryOperator (Qubits 1))
    {oracles : OracleModel} {operations : ClassicalOpModel} {ctx : RuntimeCtx .quantum}
    (tree : Tree ctx) :
    ∀ (services : ClassicalOracleModel)
      (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
        services).Environment) (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      (tree.nativeCode operator oracles operations services).execute environment Reference state =
        (state.applyUnitary fun entry => UnitaryOperator.prodTensor
          (nativeSelectedOperator operator environment.quantum tree entry.1)
          (1 : UnitaryOperator Reference)).mapClassical fun entry =>
            (entry.1, (entry.2.1,
              (entry.2.2, nativeSelectedPath operator oracles operations
                tree services entry.1))) := by
  induction tree with
  | empty ctx =>
      intro services environment Reference History historyFinite state
      rw [native_empty_execute]
      have tensorIdentity : UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register)
          (1 : UnitaryOperator Reference) = 1 := by
        apply Subtype.ext
        rw [unitaryOperator_prodTensor_identity]
        change Matrix.kroneckerMap (fun x y : ℂ => x * y)
          (1 : HilbertOperator ctx.register) (1 : HilbertOperator Reference) = 1
        exact Matrix.one_kronecker_one
      have unchanged : state.applyUnitary (fun entry => UnitaryOperator.prodTensor
          (nativeSelectedOperator operator environment.quantum (.empty ctx) entry.1)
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
      refine (native_leaf_execute operator input wire qubit environment state).trans ?_
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | @pair left right separate first second firstIH secondIH =>
      intro services environment Reference History historyFinite state
      have firstEmbedded (Ref : Register) {Past : Type} [Fintype Past]
          (initial : State (left.disjointUnion right separate) Ref
            (services.HiddenState × Past)) :=
        embed_selected_record (ContextEmbedding.alongUnion left right separate)
          (first.nativeCode operator oracles operations services)
          (nativeSelectedOperator operator environment.quantum first)
          (nativeSelectedPath operator oracles operations first services) environment
          (firstIH services environment) Ref initial
      have secondEmbedded (Ref : Register) {Past : Type} [Fintype Past]
          (initial : State (left.disjointUnion right separate) Ref
            (ClassicalOracleModel.empty.HiddenState × Past)) :=
        embed_selected_record (ContextEmbedding.alongUnionRight left right separate)
          (second.nativeCode operator oracles operations .empty)
          (nativeSelectedOperator operator environment.quantum second)
          (nativeSelectedPath operator oracles operations second .empty)
          ⟨environment.quantum, ()⟩ (secondIH .empty ⟨environment.quantum, ()⟩) Ref initial
      refine (native_pair_execute operator separate first second environment
        Reference state).trans ?_
      simp only [ClassicalOracleModel.ServiceJoin.interpretationLeft,
        ClassicalOracleModel.ServiceJoin.interpretationRight]
      rw [firstEmbedded, secondEmbedded]
      simp only [serviceInputLeft, serviceInputRight, serviceOutputLeft, serviceOutputRight,
        ExecutionState.applyUnitary_mapClassical,
        ExecutionState.executionState_mapClassical_comp,
        ExecutionState.executionState_applyUnitary_comp, selected_reference_product]
      apply ExecutionState.executionState_mapClassical_congr
      rfl

/-- The X specialization has exactly the previous full physical selected operator. -/
public lemma nativeSelectedOperator_X {oracles : OracleModel}
    (environment : oracles.Interpretation) {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    ∀ store, nativeSelectedOperator Gate.XOp environment tree store =
      selectedOperator environment tree store := by
  induction tree with
  | empty ctx => intro store; rfl
  | leaf input wire qubit => intro store; rfl
  | pair separate first second firstIH secondIH =>
      intro store
      simp only [nativeSelectedOperator, selectedOperator, firstIH, secondIH]

private lemma nativeSelectedPath_X_eq (oracles : OracleModel) (operations : ClassicalOpModel)
    {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    ∀ (services : ClassicalOracleModel) (store : Store ctx),
      nativeSelectedPath Gate.XOp oracles operations tree services store =
        selectedPath oracles operations tree services store := by
  induction tree with
  | empty ctx => intro services store; rfl
  | leaf input wire qubit =>
      intro services store
      cases input <;> rfl
  | pair separate first second firstIH secondIH =>
      intro services store
      exact congrArg₂ Prod.mk
        (firstIH services ((ContextEmbedding.alongUnion _ _ separate).store store).1)
        (secondIH .empty ((ContextEmbedding.alongUnionRight _ _ separate).store store).1)

/-- Exact X program transport retains the old complete path and every child path. -/
public lemma nativeSelectedPath_X (oracles : OracleModel) (operations : ClassicalOpModel)
    {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel) (store : Store ctx) :
    cast (congrArg Circuit.Path (nativeCode_X oracles operations tree services))
        (nativeSelectedPath Gate.XOp oracles operations tree services store) =
      selectedPath oracles operations tree services store :=
  nativeSelectedPath_X_eq oracles operations tree services store

end

end QuantumAlg.Gate.ClassicalMask.Tree
