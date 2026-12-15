/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Util.FiniteCyclicDLP
import Mathlib.Data.List.Count
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Literal.EventSyntax
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Literal.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Literal.Time
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Resources

/-! # Native event coordinates of the original all-order solver -/

namespace QuantumAlg.FiniteCyclicDLP.OrderEndpoint

open Execution

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- Literal sampling events count each fresh native group system at its real dimension. -/
macro "orderedDLPSamplingEvents% " order:term:max groupDimension:term:max : term =>
  `(let width := Nat.clog 2 (12 * $order)
    let repeats := orderedDLPRepeat% $order
    orderedDLPSamplingCounts% width repeats $groupDimension)

private lemma count_zeroPreparation (P : KnownOrderProblem G) (count : Nat) (dimension : ℕ+) :
    ResourcePool.count (model := OrderExecution.model P) (.preparation dimension)
        (ZeroPreparation.eventCost AlgorithmGate.model (OrderOracle.model P)
          (OrderBatch.layout P count) BitWord.model (ClassicalFiniteGroupOracle.model G)) =
      (OrderBatch.layout P count).dimensionCount dimension := by
  have injective : Function.Injective
      (Resource.Event.preparation (model := OrderExecution.model P)) :=
    fun _ _ equal => Resource.Event.preparation.inj equal
  simpa only [ZeroPreparation.eventCost, ResourcePool.count_ofList, ZeroPreparation.eventTrace,
    QuantumLayout.dimensionCount, QuantumLayout.dimensions, List.map_ofFn, Function.comp_def] using
    (List.count_map_of_injective (OrderBatch.layout P count).dimensions
      (Resource.Event.preparation (model := OrderExecution.model P)) injective dimension)

private lemma count_otherZeroPreparation (P : KnownOrderProblem G) (count : Nat)
    (event : Resource.Event (OrderExecution.model P))
    (different : ∀ dimension, Resource.Event.preparation dimension ≠ event) :
    ResourcePool.count event (ZeroPreparation.eventCost AlgorithmGate.model (OrderOracle.model P)
        (OrderBatch.layout P count) BitWord.model (ClassicalFiniteGroupOracle.model G)) = 0 := by
  rw [ZeroPreparation.eventCost, ResourcePool.count_ofList, ZeroPreparation.eventTrace]
  apply List.count_eq_zero_of_not_mem
  intro present
  obtain ⟨index, equal⟩ := List.mem_ofFn.mp present
  exact different ((OrderBatch.layout P count).wire index).dimension equal

private lemma samplingEventBudget_le_fit (P : KnownOrderProblem G) :
    OrderBatch.eventBudget P (sampleCount P) (OrderExecution.canonicalExpansion P) ≤
      (orderedDLPSamplingCounts% (OrderPreparation.width P) (sampleCount P)
        (OrderOracle.workspaceDimension G) : ResourcePool (OrderExecution.model P)) := by
  obtain ⟨cnot, singleQubit⟩ := finiteCyclicDLP_widthResourceBounds P
  apply ResourcePool.le_iff_count.mpr
  intro event
  cases event with
  | gate coordinate =>
      cases coordinate with
      | toffoli => simp [OrderBatch.eventBudget_toffoli_count]
      | cnot =>
          simpa [OrderBatch.eventBudget_cnot_count, publicCoordinates] using cnot
      | singleQubit =>
          simpa [OrderBatch.eventBudget_singleQubit_count, publicCoordinates] using singleQubit
  | oracle coordinate =>
      cases coordinate
      simp [OrderBatch.eventBudget_ux_count]
  | classicalOperation operation =>
      simp [OrderBatch.eventBudget, OrderBatch.cycleEventBudget, ResourcePool.count_nsmul,
        UnitaryCircuit.unitaryCircuit_event_count_classical_context,
        count_otherZeroPreparation P _ (.classicalOperation operation) (by intro; simp)]
  | classicalQuery query =>
      simp [OrderBatch.eventBudget, OrderBatch.cycleEventBudget, ResourcePool.count_nsmul,
        UnitaryCircuit.unitaryCircuit_event_count_classical_context,
        count_otherZeroPreparation P _ (.classicalQuery query) (by intro; simp)]
  | measurement dimension =>
      have measurement_eq :
          Resource.Event.measurement (model := OrderExecution.model P) (2 : ℕ+) =
            Resource.Event.measurement dimension ↔ (2 : ℕ+) = dimension :=
        ⟨Resource.Event.measurement.inj,
          congrArg (Resource.Event.measurement (model := OrderExecution.model P))⟩
      simp [OrderBatch.eventBudget, OrderBatch.cycleEventBudget, ResourcePool.count_nsmul,
        UnitaryCircuit.unitaryCircuit_event_count_classical_context,
        count_otherZeroPreparation P _ (.measurement dimension) (by intro; simp),
        OrderExecution.sampleWidth, measurement_eq, mul_ite]
  | preparation dimension =>
      have preparation_eq (value : ℕ+) :
          Resource.Event.preparation (model := OrderExecution.model P) value =
            Resource.Event.preparation dimension ↔ value = dimension :=
        ⟨Resource.Event.preparation.inj,
          congrArg (Resource.Event.preparation (model := OrderExecution.model P))⟩
      simp [OrderBatch.eventBudget, OrderBatch.cycleEventBudget, ResourcePool.count_nsmul,
        UnitaryCircuit.unitaryCircuit_event_count_classical_context, count_zeroPreparation,
        orderBatch_dimensionCount, preparation_eq]

/-- The complete original bank sampler fits its independent native event list. -/
lemma samplingEventBudget_le_literal (P : KnownOrderProblem G) :
    OrderBatch.eventBudget P (sampleCount P) (OrderExecution.canonicalExpansion P) ≤
      (orderedDLPSamplingEvents% (P.order) (OrderOracle.workspaceDimension G) :
        ResourcePool (OrderExecution.model P)) := by
  let events (repeats : Nat) : ResourcePool (OrderExecution.model P) :=
    orderedDLPSamplingCounts% (OrderPreparation.width P) repeats
      (OrderOracle.workspaceDimension G)
  exact (samplingEventBudget_le_fit P).trans
    (congrArg events (orderedDLPRepeat_eq P).symm).le

private abbrev NativePathEventCounts (P : KnownOrderProblem G) (path : (code P).Path)
    (width repeats : Nat) : Prop :=
    let pool := (code P).resourcePool path
    ResourcePool.count (model := OrderExecution.model P) (.oracle OrderOracle.Coordinate.ux)
      pool ≤ repeats ∧
      ResourcePool.count (model := OrderExecution.model P) (.gate AlgorithmGate.Coordinate.toffoli)
        pool = 0 ∧
      ResourcePool.count (model := OrderExecution.model P) (.gate AlgorithmGate.Coordinate.cnot)
        pool ≤
        repeats * (6 * width + 4 * width.choose 2 + 6 * (width / 2)) ∧
      ResourcePool.count (model := OrderExecution.model P)
        (.gate AlgorithmGate.Coordinate.singleQubit) pool ≤
        repeats * (24 * width + 6 * width.choose 2) ∧
      ResourcePool.count (OrderRecovery.Native.groupOperationEvent P) pool ≤
        if P.order = 1 then 0 else repeats * (2 * width)

/-- Gate and oracle counts of the actual path use only the fitted width and original retry count. -/
lemma code_nativeEventCounts_le (P : KnownOrderProblem G) (path : (code P).Path) :
    NativePathEventCounts P path (Nat.clog 2 (12 * P.order)) (orderedDLPRepeat% (P.order)) := by
  refine (congrArg (NativePathEventCounts P path (OrderPreparation.width P))
    (orderedDLPRepeat_eq P)).mpr ?_
  obtain ⟨toffoli, cnot, singleQubit⟩ := finiteCyclicDLP_code_nativeCounts_le_width P path
  have bounded := ResourcePool.le_iff_count.mp (code_pool_le P path)
  have query := bounded (.oracle OrderOracle.Coordinate.ux)
  have group := bounded (OrderRecovery.Native.groupOperationEvent P)
  rw [eventBudget_ux_count] at query
  rw [eventBudget_groupOperation_count] at group
  exact ⟨query, toffoli, cnot, singleQubit, group⟩

end

end QuantumAlg.FiniteCyclicDLP.OrderEndpoint
