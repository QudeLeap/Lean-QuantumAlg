/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Accounting.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.NativePaths.Prefix
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.OperationSupport
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Operations
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.WireEvents
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Literal.WordWork
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.WordSupport
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Floor.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Pool
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Pool.Attempts
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Pool.Checks
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Operations
import all QuantumAlg.Components.Classical.FirstAccepted.Resources

/-! # Complete paid runtime word-coordinate allowance -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines RetryController

noncomputable section

universe u

private lemma operationCoordinate_le_work {model : ExecutionModel}
    (coordinate : model.ClassicalCoordinate) (pool : ResourcePool model) :
    ResourcePool.count (.classicalOperation coordinate) pool ≤
      ResourcePool.weightedCount operationWeight pool := by
  induction pool using Multiset.induction_on with
  | empty => rfl
  | cons event tail previous =>
      by_cases matchEvent : event = Resource.Event.classicalOperation coordinate
      · subst event
        have raised := Nat.add_le_add_left previous 1
        simpa only [ResourcePool.count, Multiset.count_cons, ite_true,
          ResourcePool.weightedCount, Multiset.map_cons, Multiset.sum_cons, operationWeight,
          Nat.add_comm] using raised
      · have other : Resource.Event.classicalOperation coordinate ≠ event :=
          fun same => matchEvent same.symm
        have added := previous.trans (Nat.le_add_left (ResourcePool.weightedCount
          operationWeight tail) (operationWeight event))
        simpa only [ResourcePool.count, Multiset.count_cons, other, ite_false, Nat.add_zero,
          Nat.zero_add, ResourcePool.weightedCount, Multiset.map_cons, Multiset.sum_cons]
          using added

/-- Every native operation coordinate is bounded by the independently proved total word work. -/
lemma run_classical_operation_coordinate_le (geometry : Geometry)
    (G : Type u) [Group G] [Fintype G]
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (coordinate : (geometry.model G).ClassicalCoordinate)
    (path : (run geometry G fits).code.Path) :
    ResourcePool.count (.classicalOperation coordinate) ((run geometry G fits).code.resourcePool
      path) ≤ nativeOperationBudget geometry G :=
  (operationCoordinate_le_work coordinate _).trans (run_nativeOperationWork_le geometry G fits path)


private abbrev endpointWordModel
    (geometry : Geometry) (G : Type u) [Group G] [Fintype G] : ExecutionModel :=
  Geometry.model geometry G

private lemma operation_ne_query {model : ExecutionModel}
    (operation : model.ClassicalCoordinate) (query : model.ClassicalOracleCoordinate) :
    (Resource.Event.classicalOperation operation : Resource.Event model) ≠ .classicalQuery query :=
  fun same => Nat.one_ne_zero (congrArg (@operationWeight model) same)

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

private lemma scopedBody_word_absent (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (coordinate : (endpointWordModel geometry G).ClassicalCoordinate)
    (missing : .classicalOperation coordinate ∉ fullWordAllowanceAlphabet geometry G)
    (path : (scopedBody geometry G fits).Path) :
    ResourcePool.count (.classicalOperation (model := endpointWordModel geometry G) coordinate)
      ((scopedBody geometry G fits).resourcePool path) = 0 := by
  let event : Resource.Event (endpointWordModel geometry G) := .classicalOperation coordinate
  unfold scopedBody withCellsWithQuantumWires
  refine withCellsWithQuantumWiresFrom_property (model := endpointWordModel geometry G)
    (Transport.id (resultContext geometry G)) rfl (controlShapes geometry ++ retryShapes geometry)
    (fun cells distinct lift _ same extension =>
      scopedBodyAt geometry G fits cells distinct lift same extension)
    (fun _ _ code => ∀ path, ResourcePool.count event (code.resourcePool path) = 0)
    (fun _ _ _ _ _ _ available selected => available selected) ?_ path
  intro inner cells distinct move separated same extension selected
  let stage := scopedRoundsAt geometry G fits cells distinct move same extension
  let kept := RetainedCells.entryPrefix (measured geometry G) (resultShapes geometry) ++
    readoutPrefix geometry G (capacity geometry)
  let prior := ownedWorkspacePrefix extension ++ kept
  let after := (inputContext geometry G).entries
  have owned : inner.entries = prior ++ .ownedLayout ⟨3⟩ geometry.layout :: after :=
    extension.preservesEntry _ _ _ (result_entries geometry G)
  apply scopedRounds_word_absent geometry G stage coordinate missing _ selected
  intro active notWord
  apply Multiset.count_eq_zero.mpr
  intro charged
  have label := (prepareOwned_fixedWireEvents geometry G prior after ⟨3⟩ owned
    stage.inputs.order fits active).1 coordinate charged
  obtain ⟨raw, listed, same⟩ := List.mem_map.mp label
  exact notWord (List.mem_map.mpr ⟨raw, listed, congrArg Resource.Event.classicalOperation same⟩)

private lemma run_word_absent (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (coordinate : (endpointWordModel geometry G).ClassicalCoordinate)
    (missing : .classicalOperation coordinate ∉ fullWordAllowanceAlphabet geometry G)
    (path : (run geometry G fits).code.Path) :
    ResourcePool.count (.classicalOperation (model := endpointWordModel geometry G) coordinate)
      ((run geometry G fits).code.resourcePool path) = 0 := by
  let event : Resource.Event (endpointWordModel geometry G) := .classicalOperation coordinate
  have opening := prepareBank_original_count_zero geometry event
    (fun _ => by simp [event]) path.1
  have body := scopedBody_word_absent geometry G fits coordinate missing path.2.2.2
  exact (run_event_count_opening_add_scope geometry G fits event path).trans
    (congrArg₂ Nat.add opening body)

private def wordRecoveryAllowance : ResourcePool (endpointWordModel geometry G) :=
  let model := endpointWordModel geometry G
  capacity geometry • (
    slotComparisonEnvelope model (countBits geometry.orderWidth) +
      ((floorOperationEnvelope model (geometry.orderWidth + 1) geometry.phaseWidth +
        (operationPool model (.bit .and) + operationPool model (.bit .and))) +
        FirstAccepted.nativeEnvelope model geometry.phaseWidth)) +
    operationPool model (.nominalEncoding (.packOption geometry.phaseWidth))

private def wordAllowanceAlphabet : ResourcePool (endpointWordModel geometry G) :=
  guardAlphabet geometry G + (trivialAlphabet geometry G + (calibrationAlphabet geometry G +
    (selectionAlphabet geometry G + (preparationAlphabet geometry G +
      wordRecoveryAllowance geometry G))))

private lemma word_allowance_count
    (coordinate : (endpointWordModel geometry G).ClassicalCoordinate) :
    ResourcePool.count (.classicalOperation coordinate) (fullWordAllowanceAlphabet geometry G) =
      ResourcePool.count (.classicalOperation coordinate) (wordAllowanceAlphabet geometry G) := by
  let event : Resource.Event (endpointWordModel geometry G) := .classicalOperation coordinate
  have reset : event ≠ .classicalQuery .reset :=
    operation_ne_query (model := endpointWordModel geometry G) coordinate _
  have group : event ≠ .classicalQuery .groupOperation :=
    operation_ne_query (model := endpointWordModel geometry G) coordinate _
  have equality : event ≠ .classicalQuery .equalityTest :=
    operation_ne_query (model := endpointWordModel geometry G) coordinate _
  change ResourcePool.count event (fullWordAllowanceAlphabet geometry G) =
    ResourcePool.count event (wordAllowanceAlphabet geometry G)
  simp only [fullWordAllowanceAlphabet, wordAllowanceAlphabet, recoveryAlphabet, recoveryPool,
    wordRecoveryAllowance, recoveryAttemptPool, recoveryChecksPool, groupCheckPool,
    ResourcePool.count_add, ResourcePool.count_nsmul,
    ResourcePool.count_singleton_of_ne reset, ResourcePool.count_singleton_of_ne group,
    ResourcePool.count_singleton_of_ne equality, Nat.mul_zero, Nat.add_zero, Nat.zero_add]

/-- Only native word operations are scaled. The original service budget is independent. -/
private def declaredWordBudget : ResourcePool (endpointWordModel geometry G) :=
  ResourcePool.scale (wordWorkFormula geometry.orderWidth geometry.phaseWidth)
    (wordAllowanceAlphabet geometry G)

/-- The same actual code fits each independent word-coordinate multiplicity. -/
lemma run_word_coordinate_le (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (coordinate : (endpointWordModel geometry G).ClassicalCoordinate)
    (path : (run geometry G fits).code.Path) :
    ResourcePool.count (.classicalOperation (model := endpointWordModel geometry G) coordinate)
      ((run geometry G fits).code.resourcePool path) ≤
        ResourcePool.count (.classicalOperation (model := endpointWordModel geometry G) coordinate)
          (declaredWordBudget geometry G) := by
  let event : Resource.Event (endpointWordModel geometry G) := .classicalOperation coordinate
  by_cases appears : event ∈ fullWordAllowanceAlphabet geometry G
  · have positive : 1 ≤ ResourcePool.count event (wordAllowanceAlphabet geometry G) := by
      rw [← word_allowance_count geometry G coordinate]
      exact Multiset.one_le_count_iff_mem.mpr appears
    change ResourcePool.count event ((run geometry G fits).code.resourcePool path) ≤
      ResourcePool.count event (declaredWordBudget geometry G)
    rw [declaredWordBudget, ResourcePool.scale, ResourcePool.count_nsmul]
    have work := (run_classical_operation_coordinate_le geometry G fits coordinate path).trans
      (native_operation_budget_le_literal geometry G)
    exact work.trans ((Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ positive))
  · rw [run_word_absent geometry G fits coordinate appears path]
    exact Nat.zero_le _

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
