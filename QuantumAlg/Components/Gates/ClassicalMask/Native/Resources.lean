/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Parallel
public import QuantumAlg.Components.Gates.ClassicalMask.Selector.Native
public import QuantumAlg.Core.Base.Accounting.Context
public import QuantumAlg.Core.Base.Accounting.Event
public import QuantumAlg.Core.Base.Accounting.ResourcePool
public import QuantumAlg.Core.Base.Classical.Oracle
public import QuantumAlg.Core.Execution.Time
import all QuantumAlg.Components.Gates.ClassicalMask.Parallel
import all QuantumAlg.Components.Gates.ClassicalMask.Selector.Native
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Execution.Trace.Boundary

/-!
# Resources of fixed-operator parallel feedback trees

The same physical Tree compiles any source-fixed single-qubit operator.
Each actual path contributes at most one native gate per leaf, and actual
parallel composition takes the maximum of the child times. No cells or wires
are allocated. Specializing the operator to X preserves the complete program.
-/

namespace QuantumAlg.Gate.ClassicalMask.Tree

noncomputable section

/-- Count precisely the selected fixed native gates on the actual complete path. -/
public def nativeCount (operator : UnitaryOperator (Qubits 1))
    (oracles : OracleModel) (operations : ClassicalOpModel) :
    {ctx : RuntimeCtx .quantum} → (tree : Tree ctx) → (services : ClassicalOracleModel) →
      (tree.nativeCode operator oracles operations services).Path → Nat
  | _, .empty _, _, _ => 0
  | _, .leaf input wire qubit, services, path =>
      input.nativeCount operator wire qubit oracles operations services path
  | _, .pair _ first second, services, path =>
      first.nativeCount operator oracles operations services path.1 +
        second.nativeCount operator oracles operations .empty path.2

variable (operator : UnitaryOperator (Qubits 1))
  (oracles : OracleModel) (operations : ClassicalOpModel)

/-- A complete path has at most one selected single-qubit gate for each physical correction leaf. -/
public lemma nativeCount_le_width {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    ∀ (services : ClassicalOracleModel)
      (path : (tree.nativeCode operator oracles operations services).Path),
      tree.nativeCount operator oracles operations services path ≤ tree.width := by
  induction tree with
  | empty ctx => intro services path; exact Nat.le_refl 0
  | leaf input wire qubit =>
      intro services path
      exact input.nativeCount_le_one operator wire qubit oracles operations services path
  | pair separate first second leftIH rightIH =>
      intro services path
      exact Nat.add_le_add (leftIH services path.1) (rightIH .empty path.2)

/-- The event list contains exactly the selected native single-qubit gate occurrences. -/
public lemma native_eventTrace {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    ∀ (services : ClassicalOracleModel)
      (path : (tree.nativeCode operator oracles operations services).Path),
      (tree.nativeCode operator oracles operations services).eventTrace path =
        List.replicate (tree.nativeCount operator oracles operations services path)
          (Resource.Event.gate
            (model := .quantum AlgorithmGate.model oracles operations services) .singleQubit) := by
  induction tree with
  | empty ctx => intro services path; rfl
  | leaf input wire qubit =>
      intro services path
      exact input.native_eventTrace operator wire qubit oracles operations services path
  | pair separate first second leftIH rightIH =>
      intro services path
      change
        ((first.nativeCode operator oracles operations services).eventTrace path.1).map
            (Resource.Event.serviceQuantumLeft (.rightEmpty services)
              AlgorithmGate.model oracles operations) ++
          ((second.nativeCode operator oracles operations .empty).eventTrace path.2).map
            (Resource.Event.serviceQuantumRight (.rightEmpty services)
              AlgorithmGate.model oracles operations) = _
      rw [leftIH services path.1, rightIH .empty path.2]
      simp only [List.map_replicate, Resource.Event.serviceQuantumLeft,
        Resource.Event.serviceQuantumRight, nativeCount, List.replicate_add]

/-- Native event multiplicities are derived from the same full selected path. -/
public lemma native_resourcePool {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel)
    (path : (tree.nativeCode operator oracles operations services).Path) :
    (tree.nativeCode operator oracles operations services).resourcePool path =
      tree.nativeCount operator oracles operations services path •
        ResourcePool.singleton
          (model := .quantum AlgorithmGate.model oracles operations services)
          (.gate .singleQubit) := by
  rw [Circuit.resourcePool, native_eventTrace, ResourcePool.ofList_replicate, ResourcePool.scale]

/-- Every legal finite physical partition is one actual parallel quantum layer. -/
public lemma native_quantumTime_le {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    ∀ (services : ClassicalOracleModel)
      (path : (tree.nativeCode operator oracles operations services).Path),
      (tree.nativeCode operator oracles operations services).quantumTime path ≤ 1 := by
  induction tree with
  | empty ctx =>
      intro services path
      exact (Circuit.quantumTime_id
        (model := .quantum AlgorithmGate.model oracles operations services)
        (allowAllocation := false) ctx path).trans_le (Nat.zero_le 1)
  | leaf input wire qubit =>
      intro services path
      exact input.native_quantumTime_le_one operator wire qubit oracles operations services path
  | pair separate first second leftIH rightIH =>
      intro services path
      exact (Circuit.quantumTime_parallelQuantum (.rightEmpty services) separate
        (first.nativeCode operator oracles operations services)
        (second.nativeCode operator oracles operations .empty)
        path.1 path.2).trans_le
          (Nat.max_le.mpr ⟨leftIH services path.1, rightIH .empty path.2⟩)

/-- Every selected tree path visits the whole original live context and no allocation context. -/
public lemma native_visitedContexts {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel)
    (path : (tree.nativeCode operator oracles operations services).Path) :
    (tree.nativeCode operator oracles operations services).visitedContexts path = [ctx] := by
  cases tree with
  | empty ctx => rfl
  | leaf input wire qubit =>
      exact input.native_visitedContexts operator wire qubit oracles operations services path
  | pair separate first second => rfl

/-- No additional resident cell or quantum system is hidden in the correction layer. -/
public lemma native_peakResidentSpace {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel)
    (path : (tree.nativeCode operator oracles operations services).Path) :
    (tree.nativeCode operator oracles operations services).peakResidentSpace path =
      ctx.residentSpace := by
  rw [Circuit.peakResidentSpace, native_visitedContexts]
  exact SpacePool.max_eq_left zero_le

/-- The same physical roles determine the entire actual auxiliary peak. -/
public lemma native_peakAuxiliarySpace {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel)
    (path : (tree.nativeCode operator oracles operations services).Path) :
    (tree.nativeCode operator oracles operations services).peakAuxiliarySpace path =
      ctx.auxiliarySpace := by
  rw [Circuit.peakAuxiliarySpace, native_visitedContexts]
  exact SpacePool.max_eq_left zero_le

private lemma nativeCode_X_eq {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel) :
    tree.nativeCode Gate.XOp oracles operations services =
      tree.code oracles operations services := rfl

/-- X uses exactly the original stored circuit, including both arms and service routing. -/
public lemma nativeCode_X {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel) :
    tree.nativeCode Gate.XOp oracles operations services =
      tree.code oracles operations services :=
  nativeCode_X_eq oracles operations tree services

private lemma nativeCount_X_eq {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    ∀ (services : ClassicalOracleModel) (path : (tree.code oracles operations services).Path),
      tree.nativeCount Gate.XOp oracles operations services path =
        tree.xCount oracles operations services path := by
  induction tree with
  | empty ctx => intro services path; rfl
  | leaf input wire qubit =>
      intro services path
      cases input <;> rfl
  | pair separate first second firstIH secondIH =>
      intro services path
      exact congrArg₂ Nat.add (firstIH services path.1) (secondIH .empty path.2)

/-- The exact X program equality transports every complete path with its previous count. -/
public lemma nativeCount_X {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel) (path : (tree.code oracles operations services).Path) :
    tree.nativeCount Gate.XOp oracles operations services
        (cast (congrArg Circuit.Path (nativeCode_X oracles operations tree services)).symm path) =
      tree.xCount oracles operations services path :=
  nativeCount_X_eq oracles operations tree services path

/-- Changing the source-fixed one-qubit operator leaves the complete stored size unchanged. -/
public lemma native_size {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    ∀ (services : ClassicalOracleModel),
      (tree.nativeCode operator oracles operations services).size =
        (tree.code oracles operations services).size := by
  induction tree with
  | empty ctx => intro services; rfl
  | leaf input wire qubit => intro services; cases input <;> rfl
  | pair separate first second firstIH secondIH =>
      intro services
      change 1 + (first.nativeCode operator oracles operations services).size +
          (second.nativeCode operator oracles operations .empty).size =
        1 + (first.code oracles operations services).size +
          (second.code oracles operations .empty).size
      rw [firstIH services, secondIH .empty]

private lemma native_empty_quantumTime_eq (ctx : RuntimeCtx .quantum)
    (services : ClassicalOracleModel)
    (path : ((Tree.empty ctx).nativeCode operator oracles operations services).Path) :
    ((Tree.empty ctx).nativeCode operator oracles operations services).quantumTime path = 0 := rfl

/-- An empty tree has exactly zero quantum time, including in the zero-width case. -/
public lemma native_empty_quantumTime (ctx : RuntimeCtx .quantum)
    (services : ClassicalOracleModel)
    (path : ((Tree.empty ctx).nativeCode operator oracles operations services).Path) :
    ((Tree.empty ctx).nativeCode operator oracles operations services).quantumTime path = 0 :=
  native_empty_quantumTime_eq operator oracles operations ctx services path

private lemma native_resourcePool_X_eq {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel) (path : (tree.code oracles operations services).Path) :
    (tree.nativeCode Gate.XOp oracles operations services).resourcePool path =
      (tree.code oracles operations services).resourcePool path := rfl

/-- Transport by the original X program equality preserves the complete native event pool. -/
public lemma native_resourcePool_X {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel) (path : (tree.code oracles operations services).Path) :
    (tree.nativeCode Gate.XOp oracles operations services).resourcePool
        (cast (congrArg Circuit.Path (nativeCode_X oracles operations tree services)).symm path) =
      (tree.code oracles operations services).resourcePool path :=
  native_resourcePool_X_eq oracles operations tree services path

private lemma native_quantumTime_X_eq {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel) (path : (tree.code oracles operations services).Path) :
    (tree.nativeCode Gate.XOp oracles operations services).quantumTime path =
      (tree.code oracles operations services).quantumTime path := rfl

/-- Transport by the original X program equality preserves the complete parallel time. -/
public lemma native_quantumTime_X {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel) (path : (tree.code oracles operations services).Path) :
    (tree.nativeCode Gate.XOp oracles operations services).quantumTime
        (cast (congrArg Circuit.Path (nativeCode_X oracles operations tree services)).symm path) =
      (tree.code oracles operations services).quantumTime path :=
  native_quantumTime_X_eq oracles operations tree services path

end

end QuantumAlg.Gate.ClassicalMask.Tree
