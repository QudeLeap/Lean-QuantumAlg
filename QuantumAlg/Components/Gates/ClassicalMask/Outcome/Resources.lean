/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Outcome.Partition
public import QuantumAlg.Core.Base.Accounting.ClassicalWeight
public import QuantumAlg.Core.Execution.Time
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Resources
import all QuantumAlg.Core.Execution.Circuit.Allocation
import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Core.Base.Accounting.Weighted

/-!
# Exact resources of the direct outcome correction

The correction reads existing independent binary outcomes. Every complete
path contains only its selected native X gates, so it adds no classical copy,
cell allocation, or quantum system. Original roles determine the space peaks.
-/

namespace QuantumAlg.Gate.ClassicalMask

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}
  (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2))
  (distinct : Function.Injective (fun index => (output index).key))
  (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel)

/-- The whole actual event pool contains only the selected original-wire X gates. -/
public lemma outcomeCorrection_resourcePool
    (path : (outcomeCorrection target output distinct oracles operations services).Path) :
    ∃ selected ≤ width,
      (outcomeCorrection target output distinct oracles operations services).resourcePool path =
        selected • ResourcePool.singleton
          (model := .quantum AlgorithmGate.model oracles operations services)
          (.gate .singleQubit) := by
  let tree := outcomeTree target output distinct
  refine ⟨tree.xCount oracles operations services path, ?_, ?_⟩
  · exact (Tree.xCount_le_width oracles operations tree services path).trans_eq
      (outcomeTree_width target output distinct)
  · exact Tree.code_resourcePool oracles operations tree services path

/-- Independent actual cells permit the existing genuinely parallel one-layer correction. -/
public lemma outcomeCorrection_quantumTime_le
    (path : (outcomeCorrection target output distinct oracles operations services).Path) :
    (outcomeCorrection target output distinct oracles operations services).quantumTime path ≤ 1 :=
  Tree.code_quantumTime_le oracles operations (outcomeTree target output distinct) services path

/-- No classical-operation time is spent on reading the actual existing outcome cells. -/
public lemma outcomeCorrection_classicalDepth
    (path : (outcomeCorrection target output distinct oracles operations services).Path) :
    (outcomeCorrection target output distinct oracles operations services).depth
      Resource.Event.classicalOperationWeight path = 0 := by
  let code := outcomeCorrection target output distinct oracles operations services
  have bound := Circuit.depth_le_weightedCount_of_pool_le code
    Resource.Event.classicalOperationWeight (code.resourcePool path) path le_rfl
  obtain ⟨selected, _, pool⟩ :=
    outcomeCorrection_resourcePool target output distinct oracles operations services path
  have zero : ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (code.resourcePool path) = 0 := by
    rw [pool]
    simp only [ResourcePool.weightedCount_nsmul, ResourcePool.weightedCount_singleton,
      Resource.Event.classicalOperationWeight, mul_zero]
  exact Nat.eq_zero_of_le_zero (bound.trans_eq zero)

/-- Every original resident cell remains present, with no additional correction storage. -/
public lemma outcomeCorrection_peakResidentSpace
    (path : (outcomeCorrection target output distinct oracles operations services).Path) :
    (outcomeCorrection target output distinct oracles operations services).peakResidentSpace path =
      ctx.residentSpace :=
  Circuit.fixed_peakResidentSpace _ path

/-- The peak counts the actual original auxiliary roles, without reclassifying outcomes. -/
public lemma outcomeCorrection_peakAuxiliarySpace
    (path : (outcomeCorrection target output distinct oracles operations services).Path) :
    (outcomeCorrection target output distinct oracles operations services).peakAuxiliarySpace path =
      ctx.auxiliarySpace :=
  Circuit.fixed_peakAuxiliarySpace _ path

end

end QuantumAlg.Gate.ClassicalMask
