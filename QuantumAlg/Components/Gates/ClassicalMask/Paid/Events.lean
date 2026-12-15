/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Paid
public import QuantumAlg.Core.Execution.Time
import all QuantumAlg.Components.Gates.ClassicalMask.Paid
import all QuantumAlg.Components.Gates.ClassicalMask.Input
import all QuantumAlg.Components.Gates.ClassicalMask.Input.Copy
import all QuantumAlg.Components.Gates.ClassicalMask.Allocated.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Resources
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Path
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Base.Accounting.ResourcePool

/-!
# Native events and quantum time of the allocated copy-and-mask circuit

Every path executes one classical copy per supplied bit and at most one native
X per target. The classical copies have zero quantum duration; the actual
parallel correction has quantum time at most one. All counts and times come
from this circuit's own trace and dependency expression.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution ClassicalWorkspace

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}

private lemma copyInputs_eventTrace (inputs : Fin width → CInputRef ctx .bit)
    (outputs : Fin width → CWriteRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (path : (copyInputs AlgorithmGate.model oracles services inputs outputs).Path) :
    (copyInputs AlgorithmGate.model oracles services inputs outputs).eventTrace path =
      List.replicate width (.classicalOperation (.bit .copy)) := by
  refine (Circuit.forRange_eventTrace_eq width
    (fun index => copyLeaf AlgorithmGate.model oracles services (inputs index) (outputs index))
    path).trans ?_
  have each (index : Fin width)
      (selected : (copyLeaf AlgorithmGate.model oracles services
        (inputs index) (outputs index)).Path) :
      (copyLeaf AlgorithmGate.model oracles services (inputs index) (outputs index)).eventTrace
        selected = [.classicalOperation (.bit .copy)] := rfl
  simp only [each, List.ofFn_const, List.flatten_replicate_singleton]

private lemma copyInputs_pool (inputs : Fin width → CInputRef ctx .bit)
    (outputs : Fin width → CWriteRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (path : (copyInputs AlgorithmGate.model oracles services inputs outputs).Path) :
    (copyInputs AlgorithmGate.model oracles services inputs outputs).resourcePool path =
      width • ResourcePool.singleton
          (model := .quantum AlgorithmGate.model oracles BitWord.model services)
          (.classicalOperation (.bit .copy)) := by
  exact (congrArg ResourcePool.ofList
    (copyInputs_eventTrace inputs outputs oracles services path)).trans
      (ResourcePool.ofList_replicate
        (model := .quantum AlgorithmGate.model oracles BitWord.model services)
        width (.classicalOperation (.bit .copy)))

private lemma paidBody_pool (target : OwnedTarget ctx width)
    (cells : Cells ctx (copyShapes width)) (distinct : cells.Distinct)
    (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (path : (paidBody target cells distinct inputs oracles services).Path) :
    ∃ selected ≤ width,
      (paidBody target cells distinct inputs oracles services).resourcePool path =
        width • ResourcePool.singleton
          (model := .quantum AlgorithmGate.model oracles BitWord.model services)
          (.classicalOperation (.bit .copy)) +
          selected • ResourcePool.singleton
            (model := .quantum AlgorithmGate.model oracles BitWord.model services)
            (.gate .singleQubit) := by
  let tree := allocatedTree target cells distinct
  refine ⟨tree.xCount oracles BitWord.model services path.2, ?_, ?_⟩
  · exact (Tree.xCount_le_width oracles BitWord.model tree services path.2).trans_eq
      (allocatedTree_width target cells distinct)
  · exact (paidBody_resourcePool target cells distinct inputs oracles services path).trans
      (congrArg₂ (fun first second => first + second)
        (copyInputs_pool inputs (workspaceBit cells) oracles services path.1)
        (Tree.code_resourcePool oracles BitWord.model tree services path.2))

private lemma copyInputs_quantumTime (inputs : Fin width → CInputRef ctx .bit)
    (outputs : Fin width → CWriteRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (path : (copyInputs AlgorithmGate.model oracles services inputs outputs).Path) :
    (copyInputs AlgorithmGate.model oracles services inputs outputs).quantumTime path = 0 := by
  refine (Circuit.forRange_depth_eq_sum width
    (fun index => copyLeaf AlgorithmGate.model oracles services (inputs index) (outputs index))
    Resource.Event.quantumDuration path).trans ?_
  calc
    _ = ∑ _ : Fin width, 0 := Finset.sum_congr rfl (fun _ _ => rfl)
    _ = 0 := by simp only [Finset.sum_const_zero]

private lemma paidBody_quantumTime_le (target : OwnedTarget ctx width)
    (cells : Cells ctx (copyShapes width)) (distinct : cells.Distinct)
    (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (path : (paidBody target cells distinct inputs oracles services).Path) :
    (paidBody target cells distinct inputs oracles services).quantumTime path ≤ 1 := by
  let tree := allocatedTree target cells distinct
  have sequential := paidBody_depth target cells distinct inputs oracles services
    Resource.Event.quantumDuration path
  have copied := congrArg
    (fun duration => duration + (tree.code oracles BitWord.model services).quantumTime path.2)
    (copyInputs_quantumTime inputs (workspaceBit cells) oracles services path.1)
  exact (sequential.trans copied).trans_le (by
    simpa only [zero_add] using
      (Tree.code_quantumTime_le oracles BitWord.model tree services path.2))

/-- The complete native ledger has exactly the paid copies and the actually selected X gates. -/
public lemma paidCode_resourcePool (target : OwnedTarget ctx width)
    (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (path : (paidCode target inputs oracles services).Path) :
    ∃ selected ≤ width,
      (paidCode target inputs oracles services).resourcePool path =
        width • ResourcePool.singleton
          (model := .quantum AlgorithmGate.model oracles BitWord.model services)
          (.classicalOperation (.bit .copy)) +
          selected • ResourcePool.singleton
            (model := .quantum AlgorithmGate.model oracles BitWord.model services)
            (.gate .singleQubit) := by
  have every := withCellsWithQuantumWiresFrom_property
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (Transport.id ctx) rfl (copyShapes width)
    (fun cells distinct transport _ _ extension =>
      paidBody (target.underPrefix extension) cells distinct
        (fun index => transport.liftInput (inputs index)) oracles services)
    (fun _ _ code => ∀ path : code.Path, ∃ selected ≤ width,
      code.resourcePool path =
        width • ResourcePool.singleton
          (model := .quantum AlgorithmGate.model oracles BitWord.model services)
          (.classicalOperation (.bit .copy)) +
          selected • ResourcePool.singleton
            (model := .quantum AlgorithmGate.model oracles BitWord.model services)
            (.gate .singleQubit))
    (fun _ _ _ _ _ _ available => available)
    (fun cells distinct transport _ _ extension path =>
      paidBody_pool (target.underPrefix extension) cells distinct
        (fun index => transport.liftInput (inputs index)) oracles services path)
  exact every path

/-- The paid copies add no quantum duration to the actual single parallel correction layer. -/
public lemma paidCode_quantumTime_le (target : OwnedTarget ctx width)
    (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (path : (paidCode target inputs oracles services).Path) :
    (paidCode target inputs oracles services).quantumTime path ≤ 1 := by
  have every := withCellsWithQuantumWiresFrom_property
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (Transport.id ctx) rfl (copyShapes width)
    (fun cells distinct transport _ _ extension =>
      paidBody (target.underPrefix extension) cells distinct
        (fun index => transport.liftInput (inputs index)) oracles services)
    (fun _ _ code => ∀ path : code.Path, code.quantumTime path ≤ 1)
    (fun _ _ _ _ _ _ available => available)
    (fun cells distinct transport _ _ extension path =>
      paidBody_quantumTime_le (target.underPrefix extension) cells distinct
        (fun index => transport.liftInput (inputs index)) oracles services path)
  exact every path

/-- Copies are counted exactly; the same native ledger bounds X gates and has no Toffoli or CNOT. -/
public lemma paidCode_nativeCounts (target : OwnedTarget ctx width)
    (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (path : (paidCode target inputs oracles services).Path) :
    ResourcePool.count
        (model := .quantum AlgorithmGate.model oracles BitWord.model services)
        (.classicalOperation (.bit .copy))
        ((paidCode target inputs oracles services).resourcePool path) = width ∧
      ResourcePool.count
        (model := .quantum AlgorithmGate.model oracles BitWord.model services) (.gate .singleQubit)
        ((paidCode target inputs oracles services).resourcePool path) ≤ width ∧
      ResourcePool.count
        (model := .quantum AlgorithmGate.model oracles BitWord.model services) (.gate .toffoli)
        ((paidCode target inputs oracles services).resourcePool path) = 0 ∧
      ResourcePool.count
        (model := .quantum AlgorithmGate.model oracles BitWord.model services) (.gate .cnot)
        ((paidCode target inputs oracles services).resourcePool path) = 0 := by
  obtain ⟨selected, bound, ledger⟩ := paidCode_resourcePool target inputs oracles services path
  rw [ledger]
  simpa [ResourcePool.count_add, ResourcePool.count_nsmul, ResourcePool.count_singleton] using bound

end

end QuantumAlg.Gate.ClassicalMask
