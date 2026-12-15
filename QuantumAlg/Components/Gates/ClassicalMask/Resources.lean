/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Parallel
public import QuantumAlg.Components.Gates.ClassicalMask.Selector.Resources
public import QuantumAlg.Core.Base.Accounting.Context
public import QuantumAlg.Core.Base.Accounting.Event
public import QuantumAlg.Core.Base.Accounting.ResourcePool
public import QuantumAlg.Core.Base.Classical.Oracle
public import QuantumAlg.Core.Execution.Time
import all QuantumAlg.Components.Gates.ClassicalMask.Parallel
import all QuantumAlg.Components.Gates.ClassicalMask.Selector.Resources
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Execution.Trace.Boundary

/-!
# Actual event and parallel-time accounting of fixed mask trees

Every stored-arm path contributes zero or one native X event per leaf. Service
routing preserves those native coordinates. The time proof uses the actual
parallel dependency expression at every node and applies to any finite legal
partition, without an assumed mask value or an assumed bound on its width.
-/

namespace QuantumAlg.Gate.ClassicalMask.Tree

noncomputable section

variable (oracles : OracleModel) (operations : ClassicalOpModel)

/-- A complete path has at most one selected X for each physical correction leaf. -/
public lemma xCount_le_width {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    ∀ (services : ClassicalOracleModel) (path : (tree.code oracles operations services).Path),
      tree.xCount oracles operations services path ≤ tree.width := by
  induction tree with
  | empty ctx => intro services path; exact Nat.le_refl 0
  | leaf input wire qubit =>
      intro services path
      exact input.selector_xCount_le_one wire qubit oracles operations services path
  | pair separate first second leftIH rightIH =>
      intro services path
      exact Nat.add_le_add (leftIH services path.1) (rightIH .empty path.2)

/-- The event list contains exactly the selected native X occurrences. -/
public lemma code_eventTrace {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    ∀ (services : ClassicalOracleModel) (path : (tree.code oracles operations services).Path),
      (tree.code oracles operations services).eventTrace path =
        List.replicate (tree.xCount oracles operations services path)
          (Resource.Event.gate
            (model := .quantum AlgorithmGate.model oracles operations services) .singleQubit) := by
  induction tree with
  | empty ctx => intro services path; rfl
  | leaf input wire qubit =>
      intro services path
      exact input.selector_eventTrace wire qubit oracles operations services path
  | pair separate first second leftIH rightIH =>
      intro services path
      change
        ((first.code oracles operations services).eventTrace path.1).map
            (Resource.Event.serviceQuantumLeft (.rightEmpty services)
              AlgorithmGate.model oracles operations) ++
          ((second.code oracles operations .empty).eventTrace path.2).map
            (Resource.Event.serviceQuantumRight (.rightEmpty services)
              AlgorithmGate.model oracles operations) = _
      rw [leftIH services path.1, rightIH .empty path.2]
      simp only [List.map_replicate, Resource.Event.serviceQuantumLeft,
        Resource.Event.serviceQuantumRight, xCount, List.replicate_add]

/-- Native event multiplicities are derived from the same full selected path. -/
public lemma code_resourcePool {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel) (path : (tree.code oracles operations services).Path) :
    (tree.code oracles operations services).resourcePool path =
      tree.xCount oracles operations services path •
        ResourcePool.singleton
          (model := .quantum AlgorithmGate.model oracles operations services)
          (.gate .singleQubit) := by
  rw [Circuit.resourcePool, code_eventTrace, ResourcePool.ofList_replicate, ResourcePool.scale]

/-- Every legal finite physical partition is one actual parallel quantum layer. -/
public lemma code_quantumTime_le {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    ∀ (services : ClassicalOracleModel) (path : (tree.code oracles operations services).Path),
      (tree.code oracles operations services).quantumTime path ≤ 1 := by
  induction tree with
  | empty ctx =>
      intro services path
      exact (Circuit.quantumTime_id
        (model := .quantum AlgorithmGate.model oracles operations services)
        (allowAllocation := false) ctx path).trans_le (Nat.zero_le 1)
  | leaf input wire qubit =>
      intro services path
      exact input.selector_quantumTime_le_one wire qubit oracles operations services path
  | pair separate first second leftIH rightIH =>
      intro services path
      exact (Circuit.quantumTime_parallelQuantum (.rightEmpty services) separate
        (first.code oracles operations services) (second.code oracles operations .empty)
        path.1 path.2).trans_le
          (Nat.max_le.mpr ⟨leftIH services path.1, rightIH .empty path.2⟩)

/-- Every selected tree path visits the whole original live context and no allocation context. -/
public lemma code_visitedContexts {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel) (path : (tree.code oracles operations services).Path) :
    (tree.code oracles operations services).visitedContexts path = [ctx] := by
  cases tree with
  | empty ctx => rfl
  | leaf input wire qubit =>
      exact input.selector_visitedContexts wire qubit oracles operations services path
  | pair separate first second => rfl

/-- No additional resident cell or quantum system is hidden in the correction layer. -/
public lemma code_peakResidentSpace {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel) (path : (tree.code oracles operations services).Path) :
    (tree.code oracles operations services).peakResidentSpace path = ctx.residentSpace := by
  rw [Circuit.peakResidentSpace, code_visitedContexts]
  exact SpacePool.max_eq_left zero_le

/-- The same physical roles determine the entire actual auxiliary peak. -/
public lemma code_peakAuxiliarySpace {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel) (path : (tree.code oracles operations services).Path) :
    (tree.code oracles operations services).peakAuxiliarySpace path = ctx.auxiliarySpace := by
  rw [Circuit.peakAuxiliarySpace, code_visitedContexts]
  exact SpacePool.max_eq_left zero_le

end

end QuantumAlg.Gate.ClassicalMask.Tree
