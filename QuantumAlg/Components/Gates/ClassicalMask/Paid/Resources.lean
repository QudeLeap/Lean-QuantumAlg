/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Paid
public import QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Components.Gates.ClassicalMask.Paid
import all QuantumAlg.Components.Gates.ClassicalMask.Input
import all QuantumAlg.Components.Gates.ClassicalMask.Input.Copy
import all QuantumAlg.Components.Gates.ClassicalMask.Allocated.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Resources
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Path
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Space
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction
import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Core.Base.Accounting.Weighted

/-!
# Classical time and live storage of copied-bit corrections

Each copied bit contributes one sequential native classical operation. The
parallel correction contains only quantum X gates, so its classical-operation
duration is zero. The lexical scopes add the copied bit cells to the complete
caller storage while retaining the existing quantum bank.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution ClassicalWorkspace

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}

/-- The sequential copy range has one unit-duration classical instruction per input bit. -/
lemma copyInputs_classicalDepth (inputs : Fin width → CInputRef ctx .bit)
    (outputs : Fin width → CWriteRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (path : (copyInputs AlgorithmGate.model oracles services inputs outputs).Path) :
    (copyInputs AlgorithmGate.model oracles services inputs outputs).depth
      Resource.Event.classicalOperationWeight path = width := by
  have depth := Circuit.forRange_depth_eq_sum width
    (fun index => copyLeaf AlgorithmGate.model oracles services (inputs index) (outputs index))
    Resource.Event.classicalOperationWeight path
  calc
    _ = ∑ _index : Fin width, (1 : Nat) :=
      depth.trans (Finset.sum_congr rfl (fun _ _ => rfl))
    _ = width := by simp

/-- Classical-operation duration vanishes on the correction's purely quantum event pool. -/
lemma allocatedCorrection_classicalDepth (target : OwnedTarget ctx width)
    (cells : Cells ctx (copyShapes width)) (distinct : cells.Distinct)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (path : (allocatedCorrection target cells distinct oracles BitWord.model services).Path) :
    (allocatedCorrection target cells distinct oracles BitWord.model services).depth
      Resource.Event.classicalOperationWeight path = 0 := by
  let tree := allocatedTree target cells distinct
  have bound := Circuit.depth_le_weightedCount_of_pool_le
    (tree.code oracles BitWord.model services) Resource.Event.classicalOperationWeight
    ((tree.code oracles BitWord.model services).resourcePool path) path le_rfl
  have pool := Tree.code_resourcePool oracles BitWord.model tree services path
  have zero : ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((tree.code oracles BitWord.model services).resourcePool path) = 0 := by
    refine (congrArg (ResourcePool.weightedCount Resource.Event.classicalOperationWeight)
      pool).trans ?_
    simp only [ResourcePool.weightedCount_nsmul, ResourcePool.weightedCount_singleton,
      Resource.Event.classicalOperationWeight, mul_zero]
  exact Nat.eq_zero_of_le_zero (bound.trans_eq zero)

/-- The complete body spends exactly the copy count in classical-operation time. -/
lemma paidBody_classicalDepth (target : OwnedTarget ctx width)
    (cells : Cells ctx (copyShapes width)) (distinct : cells.Distinct)
    (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (path : (paidBody target cells distinct inputs oracles services).Path) :
    (paidBody target cells distinct inputs oracles services).depth
      Resource.Event.classicalOperationWeight path = width := by
  exact (paidBody_depth target cells distinct inputs oracles services
    Resource.Event.classicalOperationWeight path).trans
      ((congrArg₂ Nat.add
        (copyInputs_classicalDepth inputs (workspaceBit cells) oracles services path.1)
        (allocatedCorrection_classicalDepth target cells distinct oracles services path.2)).trans
          (Nat.add_zero width))

/-- Lexical allocation and release retain the same exact classical-operation time. -/
public lemma paidCode_classicalDepth (target : OwnedTarget ctx width)
    (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (path : (paidCode target inputs oracles services).Path) :
    (paidCode target inputs oracles services).depth
      Resource.Event.classicalOperationWeight path = width := by
  have every := withCellsWithQuantumWiresFrom_property
    (model := .quantum AlgorithmGate.model oracles BitWord.model services) (Transport.id ctx) rfl
    (copyShapes width)
    (fun cells distinct transport _ _ extension =>
      paidBody (target.underPrefix extension) cells distinct
        (fun index => transport.liftInput (inputs index)) oracles services)
    (fun _ _ code => ∀ selected : code.Path,
      code.depth Resource.Event.classicalOperationWeight selected = width)
    (fun _ _ _ _ _ _ available => available)
    (fun cells distinct transport _ _ extension selected =>
      paidBody_classicalDepth (target.underPrefix extension) cells distinct
        (fun index => transport.liftInput (inputs index)) oracles services selected)
  exact every path

/-- Resident peak includes all copied cells and every original caller resource. -/
public lemma paidCode_peakResidentSpace_le (target : OwnedTarget ctx width)
    (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (path : (paidCode target inputs oracles services).Path) :
    (paidCode target inputs oracles services).peakResidentSpace path ≤
      ((copyShapes width).map (SpacePool.ofShape (kind := .quantum))).sum +
        ctx.residentSpace := by
  have bound := withCellsWithQuantumWiresFrom_resident_le
    (model := .quantum AlgorithmGate.model oracles BitWord.model services) (Transport.id ctx) rfl
    (copyShapes width)
    (fun cells distinct transport _ _ extension =>
      paidBody (target.underPrefix extension) cells distinct
        (fun index => transport.liftInput (inputs index)) oracles services) 0
    (by
      intro inner cells distinct transport _ _ extension selected
      simpa only [paidBody_peakResidentSpace, zero_add] using
        (le_rfl : inner.residentSpace ≤ inner.residentSpace)) path
  exact bound.trans_eq (by simp only [add_zero])

/-- Auxiliary peak charges the same copied cells in addition to existing auxiliary storage. -/
public lemma paidCode_peakAuxiliarySpace_le (target : OwnedTarget ctx width)
    (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (path : (paidCode target inputs oracles services).Path) :
    (paidCode target inputs oracles services).peakAuxiliarySpace path ≤
      ((copyShapes width).map (SpacePool.ofShape (kind := .quantum))).sum +
        ctx.auxiliarySpace := by
  have bound := withCellsWithQuantumWiresFrom_auxiliary_le
    (model := .quantum AlgorithmGate.model oracles BitWord.model services) (Transport.id ctx) rfl
    (copyShapes width)
    (fun cells distinct transport _ _ extension =>
      paidBody (target.underPrefix extension) cells distinct
        (fun index => transport.liftInput (inputs index)) oracles services) 0
    (by
      intro inner cells distinct transport _ _ extension selected
      simpa only [paidBody_peakAuxiliarySpace, zero_add] using
        (le_rfl : inner.auxiliarySpace ≤ inner.auxiliarySpace)) path
  exact bound.trans_eq (by simp only [add_zero])

end

end QuantumAlg.Gate.ClassicalMask
