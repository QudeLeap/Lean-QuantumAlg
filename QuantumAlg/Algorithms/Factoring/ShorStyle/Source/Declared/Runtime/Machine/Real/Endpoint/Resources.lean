/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Resources
import all QuantumAlg.Core.Execution.Circuit.Weighted

/-! # Native event and dependency bounds for the genuine capacity-Shor endpoint -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine

noncomputable section

private def initialBudget (width : Nat) : ResourcePool (CapacityQuery.model width) :=
  ResourcePool.singleton (model := CapacityQuery.model width) (.classicalOperation
      (BitWord.selectedCoordinate (execution := CapacityQuery.model width) (.bit .xor))) +
    (3 * width) • ResourcePool.singleton (model := CapacityQuery.model width)
      (.preparation (2 : ℕ+))

/-- Independent capacity-only native event allowance for the exact complete caller program. -/
def eventBudget (width count : Nat) : ResourcePool (CapacityQuery.model width) :=
  initialBudget width + CapacityLoop.eventBudget width count

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (width : Nat)

private lemma ready_pool_eq (path : (ready base noQuantum width).Path) :
    (ready base noQuantum width).resourcePool path = initialBudget width := by
  let n := CapacityZero.geometryIndex width
  have transfer (k : Nat) (same : modulusBits n = k)
      (selected : (readyAt base noQuantum n k same).Path) :
      (readyAt base noQuantum n k same).resourcePool selected = initialBudget k := by
    subst k
    change (Initialized.ready base noQuantum n).resourcePool selected = _
    refine (Initialized.ready_pool_eq base noQuantum n selected).trans ?_
    simp only [Initialized.readyEnvelope, bankQubits_eq_three_mul, initialBudget]
    rfl
  exact transfer width (CapacityZero.geometry_width width) path

private lemma empty_pool_eq (positive : 0 < width)
    (path : (CapacityZero.run base noQuantum width positive).code.Path) :
    (CapacityZero.run base noQuantum width positive).code.resourcePool path =
      eventBudget width 0 := by
  let n := CapacityZero.geometryIndex width
  let atWidth := fun k => AlgorithmRun (CapacityQuery.model k) base
    (CapacityZero.post base noQuantum width) (.option (.unsignedWord k))
  let physical : atWidth (modulusBits n) := CapacityZero.atGeometry base noQuantum n
  have transfer (k : Nat) (same : modulusBits n = k)
      (selected : (cast (congrArg atWidth same) physical).code.Path) :
      (cast (congrArg atWidth same) physical).code.resourcePool selected = eventBudget k 0 := by
    subst k
    change (CapacityZero.atGeometry base noQuantum n).code.resourcePool selected = _
    refine (CapacityZero.atGeometry_pool_eq base noQuantum n selected).trans ?_
    simp only [Initialized.readyEnvelope, bankQubits_eq_three_mul, eventBudget, initialBudget,
      CapacityLoop.eventBudget, CapacityLoop.terminalBudget, ResourcePool.scale_zero,
      zero_add]
    rfl
  exact transfer width (CapacityZero.geometry_width width) path

/-- The original initialization and chronological attempts bound all actual native coordinates. -/
lemma runAtCount_pool_le (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) (count : Nat)
    (path : (runAtCount base noQuantum width positive modulus count).code.Path) :
    (runAtCount base noQuantum width positive modulus count).code.resourcePool path ≤
      eventBudget width count := by
  cases count with
  | zero => exact (empty_pool_eq base noQuantum width positive path).le
  | succ count =>
      let initial := ready base noQuantum width
      let stored := liftInput base noQuantum width modulus
      let feedback := refs base noQuantum width
      let wires := bankWires base noQuantum width
      let loop := CapacityLoop.code stored feedback wires (count + 1)
      change ResourcePool.ofList (initial.eventTrace path.1 ++ loop.eventTrace path.2) ≤ _
      rw [ResourcePool.ofList_append]
      exact add_le_add (ready_pool_eq base noQuantum width path.1).le
        (CapacityLoop.code_pool_le stored feedback wires (count + 1) path.2)

/-- Every supported chronological path fits the native-time budget of these same stages. -/
lemma runAtCount_depth_le (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) (count : Nat)
    (duration : Resource.Event (CapacityQuery.model width) → Nat)
    (path : (runAtCount base noQuantum width positive modulus count).code.Path) :
    (runAtCount base noQuantum width positive modulus count).code.depth duration path ≤
      ResourcePool.weightedCount duration (eventBudget width count) := by
  let actual := runAtCount base noQuantum width positive modulus count
  exact Circuit.depth_le_weightedCount_of_pool_le actual.code duration
    (eventBudget width count) path (runAtCount_pool_le base noQuantum width
      positive modulus count path)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine
