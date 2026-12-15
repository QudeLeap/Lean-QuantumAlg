/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.Exact.Native.Endpoint
public import QuantumAlg.Core.Base.Accounting.ResourcePool
public import QuantumAlg.Core.Base.Accounting.ClassicalWeight
public import QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Endpoint
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Resources
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Runtime.Coordinates
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Resources
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed.Resources
import all QuantumAlg.Components.Classical.TerminalDecode.Retained
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Core.Base.Depth.WeightedCost

/-!
# Actual source-query count of complete native exact decoding

The physical source sample invokes its declared modular-exponentiation oracle
once. The retained classical decoder adds no quantum query.
-/

namespace QuantumAlg.OrderFinding.Exact.NativeEndpoint

noncomputable section

/-- The public algorithm's same execution contains exactly one source query. -/
public lemma exactOrderFinding_algorithm_modExpCount (t width : Nat)
    (path : (algorithm t width).run.code.Path) :
    ResourcePool.count (model := Sampling.Native.model t width)
      (.oracle UnitarySource.Coordinate.ordinary)
      ((algorithm t width).run.code.resourcePool path) = 1 :=
  (Runtime.code_count_nonclassical t width path (.oracle UnitarySource.Coordinate.ordinary)
    (fun operation => by simp)).trans (by
      simp [Sampling.Native.eventBudget, Sampling.Native.unitaryBudget])

/-- Exact native coordinates and the single source query belong to the complete
named execution, including its actual classical recovery tail. -/
public lemma exactOrderFinding_algorithm_nativeCounts (t width : Nat)
    (path : (algorithm t width).run.code.Path) :
    ResourcePool.count (model := Sampling.Native.model t width) (.gate .singleQubit)
        ((algorithm t width).run.code.resourcePool path) = 2 * t + 3 * t.choose 2 ∧
    ResourcePool.count (model := Sampling.Native.model t width) (.gate .cnot)
        ((algorithm t width).run.code.resourcePool path) =
          2 * t.choose 2 + 3 * (t / 2) ∧
    ResourcePool.count (model := Sampling.Native.model t width) (.gate .toffoli)
        ((algorithm t width).run.code.resourcePool path) = 0 ∧
    ResourcePool.count (model := Sampling.Native.model t width)
        (.oracle UnitarySource.Coordinate.ordinary)
        ((algorithm t width).run.code.resourcePool path) = 1 ∧
    ResourcePool.count (model := Sampling.Native.model t width) (.measurement (2 : ℕ+))
        ((algorithm t width).run.code.resourcePool path) = t := by
  constructor
  · simpa [algorithm, Runtime.algorithm, Sampling.Native.eventBudget,
      Sampling.Native.unitaryBudget] using
      Runtime.code_count_nonclassical t width path (.gate .singleQubit) (fun operation => by simp)
  constructor
  · simpa [algorithm, Runtime.algorithm, Sampling.Native.eventBudget,
      Sampling.Native.unitaryBudget] using
      Runtime.code_count_nonclassical t width path (.gate .cnot) (fun operation => by simp)
  constructor
  · simpa [algorithm, Runtime.algorithm, Sampling.Native.eventBudget,
      Sampling.Native.unitaryBudget] using
      Runtime.code_count_nonclassical t width path (.gate .toffoli) (fun operation => by simp)
  constructor
  · simpa [algorithm, Runtime.algorithm, Sampling.Native.eventBudget,
      Sampling.Native.unitaryBudget] using
      Runtime.code_count_nonclassical t width path (.oracle UnitarySource.Coordinate.ordinary)
        (fun operation => by simp)
  simpa [algorithm, Runtime.algorithm, Sampling.Native.eventBudget,
      Sampling.Native.unitaryBudget] using
      Runtime.code_count_nonclassical t width path (.measurement (2 : ℕ+))
        (fun operation => by simp)

/-- The real sample packing and retained decoder have a linear native
classical-operation allowance on every complete execution path. -/
public lemma exactOrderFinding_algorithm_classicalOperations_le (t width : Nat)
    (path : (algorithm t width).run.code.Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((algorithm t width).run.code.resourcePool path) ≤ 2 * t + 1 := by
  have allowance : ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (eventBudget t width) = 2 * t + 1 := by
    simp [eventBudget, Sampling.Native.eventBudget,
      Sampling.Native.unitaryBudget, ClassicalRoutines.TerminalDecode.envelope,
      ClassicalRoutines.TerminalDecode.bitEnvelope,
      ClassicalRoutines.TerminalDecode.shiftEvent,
      ClassicalRoutines.TerminalDecode.incrementEvent, ResourcePool.scale,
      Resource.Event.classicalOperationWeight]
    omega
  exact (ResourcePool.weightedCount_mono Resource.Event.classicalOperationWeight
    (Runtime.runtimeExact_events_le t width path)).trans_eq allowance

end

end QuantumAlg.OrderFinding.Exact.NativeEndpoint
