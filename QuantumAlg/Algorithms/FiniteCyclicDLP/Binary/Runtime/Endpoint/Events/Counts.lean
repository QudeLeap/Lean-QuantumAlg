/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Geometry
public import QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Contract.Fields
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.WireEvents
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.WordSupport

/-! # Complete event accounting for the registered borrowed-input run -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution
open Geometry (ofProblem ofProblem_fits)

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)

private def physicalEventBudget : ResourcePool ((ofProblem source).model G) :=
  let geometry := ofProblem source
  let original := BinaryEndpoint.publicCoordinates source
  let count := BinaryEndpoint.sampleCount source
  ResourcePool.ofCounts
    [(.oracle .ux, original.uxQueries),
      (.gate .singleQubit, original.singleQubitGates),
      (.gate .cnot, original.cnotGates),
      (.classicalQuery .groupOperation, original.groupOperations),
      (.classicalQuery .reset, count),
      (.classicalQuery .equalityTest, count),
      (.preparation (2 : ℕ+), (ofProblem source).qubitCount),
      (.measurement (2 : ℕ+),
        capacity geometry * (4 * geometry.phaseWidth + geometry.orderWidth))]

/-- The original supported quantum and group limits plus the paid width-based word allowance. -/
public def completeEventBudget :
    ResourcePool (Geometry.model (Geometry.ofProblem source) G) :=
  physicalEventBudget source + declaredWordBudget (ofProblem source) G

private lemma measurementEvent_eq {d : ℕ+} :
    (Resource.Event.measurement (model := ((ofProblem source).model G)) (2 : ℕ+) = .measurement d) ↔
      (2 : ℕ+) = d := by
  constructor
  · intro same
    injection same
  · intro same
    rw [same]

private lemma preparationEvent_eq {d : ℕ+} :
    (Resource.Event.preparation (model := ((ofProblem source).model G)) (2 : ℕ+) = .preparation d) ↔
      (2 : ℕ+) = d := by
  constructor
  · intro same
    injection same
  · intro same
    rw [same]

private structure CompleteEventCounts
    (actual : ResourcePool ((ofProblem source).model G)) : Prop where
  query : ResourcePool.count (model := (ofProblem source).model G) (.oracle .ux) actual ≤
    (BinaryEndpoint.publicCoordinates source).uxQueries
  cnot : ResourcePool.count (model := (ofProblem source).model G) (.gate .cnot) actual ≤
    (BinaryEndpoint.publicCoordinates source).cnotGates
  single : ResourcePool.count (model := (ofProblem source).model G) (.gate .singleQubit) actual ≤
    (BinaryEndpoint.publicCoordinates source).singleQubitGates
  toffoli : ResourcePool.count (model := (ofProblem source).model G) (.gate .toffoli) actual = 0
  group : ResourcePool.count (model := (ofProblem source).model G)
      (.classicalQuery .groupOperation) actual ≤
    (BinaryEndpoint.publicCoordinates source).groupOperations
  reset : ResourcePool.count (model := (ofProblem source).model G) (.classicalQuery .reset) actual ≤
    BinaryEndpoint.sampleCount source
  equalityTest :
    ResourcePool.count (model := (ofProblem source).model G)
        (.classicalQuery .equalityTest) actual ≤
      BinaryEndpoint.sampleCount source
  preparation : ∀ dimension : ℕ+,
    ResourcePool.count (model := (ofProblem source).model G) (.preparation dimension) actual =
      ResourcePool.count (model := (ofProblem source).model G) (.preparation dimension)
        (ResourcePool.singleton (.preparation (2 : ℕ+)) (ofProblem source).qubitCount)
  measurement : ∀ dimension : ℕ+,
    ResourcePool.count (model := (ofProblem source).model G) (.measurement dimension) actual ≤
      capacity (ofProblem source) *
        (4 * (ofProblem source).phaseWidth + (ofProblem source).orderWidth) *
        (if (2 : ℕ+) = dimension then 1 else 0)
  word : ∀ coordinate : ((ofProblem source).model G).ClassicalCoordinate,
    ResourcePool.count (model := (ofProblem source).model G)
        (.classicalOperation coordinate) actual ≤
      ResourcePool.count (model := (ofProblem source).model G) (.classicalOperation coordinate)
        (declaredWordBudget (ofProblem source) G)

private lemma completeEventBudget_of_counts (actual : ResourcePool ((ofProblem source).model G))
    (accounted : CompleteEventCounts source actual) :
    actual ≤ completeEventBudget source := by
  let physical := physicalEventBudget source
  let word := declaredWordBudget (ofProblem source) G
  let nativeModel := (ofProblem source).model G
  have subPhysical (event : Resource.Event nativeModel)
      (shown : ResourcePool.count event actual ≤ ResourcePool.count event physical) :
      ResourcePool.count event actual ≤ ResourcePool.count event (physical + word) := by
    rw [ResourcePool.count_add]
    exact shown.trans (Nat.le_add_right _ _)
  refine (@ResourcePool.le_iff_count nativeModel actual (physical + word)).mpr ?_
  intro event
  cases event with
  | oracle coordinate =>
    cases coordinate
    apply subPhysical
    simpa [physical, physicalEventBudget, ResourcePool.resourcePool_count_ofCounts] using
      accounted.query
  | gate coordinate =>
    apply subPhysical
    cases coordinate with
    | toffoli =>
      rw [accounted.toffoli]
      exact Nat.zero_le _
    | cnot =>
      simpa [physical, physicalEventBudget, ResourcePool.resourcePool_count_ofCounts] using
        accounted.cnot
    | singleQubit =>
      simpa [physical, physicalEventBudget, ResourcePool.resourcePool_count_ofCounts] using
        accounted.single
  | classicalQuery coordinate =>
    apply subPhysical
    cases coordinate with
    | groupOperation =>
      simpa [physical, physicalEventBudget, ResourcePool.resourcePool_count_ofCounts] using
        accounted.group
    | reset =>
      simpa [physical, physicalEventBudget, ResourcePool.resourcePool_count_ofCounts] using
        accounted.reset
    | equalityTest =>
      simpa [physical, physicalEventBudget, ResourcePool.resourcePool_count_ofCounts] using
        accounted.equalityTest
  | classicalOperation coordinate =>
    rw [ResourcePool.count_add]
    exact (accounted.word coordinate).trans (Nat.le_add_left _ _)
  | preparation dimension =>
    apply subPhysical
    simpa [physical, physicalEventBudget, ResourcePool.resourcePool_count_ofCounts,
      preparationEvent_eq source] using (accounted.preparation dimension).le
  | measurement dimension =>
    apply subPhysical
    by_cases qubit : (2 : ℕ+) = dimension <;>
      simpa [physical, physicalEventBudget, ResourcePool.resourcePool_count_ofCounts,
        measurementEvent_eq source, qubit] using accounted.measurement dimension

/-- The complete observations belong to the same supported path of the actual program. -/
private lemma run_complete_event_counts {Reference : Register}
    (input : OracleInput ((ofProblem source).model G).classicalOracles
      (inputContext (ofProblem source) G) Reference)
    (admitted : InputAdmitted (ofProblem source) source (proofEnvironment source)
      input.caller.localState)
    (path : (endpointRun source).code.Path)
    (supported : (endpointRun source).Supports (proofEnvironment source)
      Reference input.state path) :
    let actual := (endpointRun source).code.resourcePool path
    CompleteEventCounts source actual := by
  intro actual
  have checked := @original_supported_native_bounds G _ _ source Reference input admitted
    path supported
  have available := @original_supported_service_bound G _ _ source Reference input admitted
    path supported
  have reset : ResourcePool.count (model := (ofProblem source).model G)
        (.classicalQuery .reset) actual ≤
    BinaryEndpoint.sampleCount source :=
    by simpa only [ServicePathLimit, groupServiceCallsPerAttempt, Nat.mul_one] using
      available .reset
  have equalityTest :
      ResourcePool.count (model := (ofProblem source).model G)
        (.classicalQuery .equalityTest) actual ≤
        BinaryEndpoint.sampleCount source :=
    by simpa only [ServicePathLimit, groupServiceCallsPerAttempt, Nat.mul_one] using
      available .equalityTest
  let geometry := ofProblem source
  let fitted := ofProblem_fits source
  exact {
    query := checked.1
    cnot := checked.2.1
    single := checked.2.2.1
    toffoli := run_toffoli_event_count_zero geometry G fitted path
    group := checked.2.2.2.1
    reset := reset
    equalityTest := equalityTest
    preparation := fun dimension => run_preparation_event_count geometry G fitted dimension path
    measurement := fun dimension => run_measurement_event_count_le geometry G fitted dimension path
    word := fun coordinate => run_word_coordinate_le geometry G fitted coordinate path }

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
