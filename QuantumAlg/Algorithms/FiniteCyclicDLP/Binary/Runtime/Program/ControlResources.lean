/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Program.Order
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Accounting.ZeroDepth
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.Trivial.Native.Resources

/-! # Actual guard and calibration paths have only their native classical operation charges -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}

local notation "m" => Geometry.model geometry G

private lemma orderGuard_depth_zero (inputs : Inputs geometry G ctx)
    (one : CWriteRef ctx (.unsignedWord (geometry.orderWidth + 1))) (flag : CWriteRef ctx .bit)
    (duration : Resource.Event m → Nat)
    (none : ∀ coordinate, duration (.classicalOperation coordinate) = 0)
    (path : (orderGuard inputs one flag).Path) :
    (orderGuard inputs one flag).depth duration path = 0 := by
  let load := ConstantWord.circuit (model := m) one 1
  let compare := BitWord.instruction (execution := m) (orderComparison inputs one flag)
  change load.depth duration path.1 + compare.depth duration path.2 = 0
  have bound := ConstantWord.constantWord_depth_le (model := m) one 1 duration path.1
  have loadZero : load.depth duration path.1 = 0 := Nat.eq_zero_of_le_zero
    (by simpa only [ConstantWord.shiftEvent, ConstantWord.incrementEvent, none, Nat.add_zero,
      Nat.mul_zero] using bound)
  rw [loadZero]
  unfold compare
  rw [BitWord.bitWord_instruction_depth, none]

private lemma orderGuard_count_zero (inputs : Inputs geometry G ctx)
    (one : CWriteRef ctx (.unsignedWord (geometry.orderWidth + 1))) (flag : CWriteRef ctx .bit)
    (event : Resource.Event m) (outside : ∀ coordinate, .classicalOperation coordinate ≠ event)
    (path : (orderGuard inputs one flag).Path) :
    ResourcePool.count event ((orderGuard inputs one flag).resourcePool path) = 0 :=
  count_zero_of_depth_zero _ event path (orderGuard_depth_zero inputs one flag _ (fun coord =>
    DepthExpr.indicator_of_ne (outside coord)) path)

private lemma calibration_count_zero (inputs : Inputs geometry G ctx)
    (frame : Binary.RetryController.Frame ctx geometry.orderWidth geometry.phaseWidth)
    (event : Resource.Event m) (outside : ∀ coordinate, .classicalOperation coordinate ≠ event)
    (path : (Binary.RetryController.into (model := m) inputs.order frame).Path) :
    ResourcePool.count event
      ((Binary.RetryController.into (model := m) inputs.order frame).resourcePool path) = 0 := by
  apply count_zero_of_depth_zero
  apply Nat.eq_zero_of_le_zero
  simpa only [Nat.mul_zero] using Binary.RetryController.into_depth_le
    (duration := DepthExpr.indicator event) (cost := 0)
    (fun coordinate => (DepthExpr.indicator_of_ne (outside coordinate)).le) inputs.order frame
    path

private lemma trivial_count_zero (output : CWriteRef ctx (.option
    (.unsignedWord geometry.phaseWidth))) (event : Resource.Event m)
    (outside : ∀ coordinate, .classicalOperation coordinate ≠ event)
    (path : (FiniteCyclicDLP.Trivial.Native.zeroInto (model := m) output).Path) :
    ResourcePool.count event
      ((FiniteCyclicDLP.Trivial.Native.zeroInto (model := m) output).resourcePool path) = 0 := by
  rw [FiniteCyclicDLP.Trivial.Native.zeroInto_resourcePool]
  simp [FiniteCyclicDLP.Trivial.Native.zeroEvents, ResourcePool.count_singleton, outside]

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
