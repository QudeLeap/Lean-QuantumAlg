/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.BodyPaths
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint

/-! # Physical bank opening and retained output allocation precede the paid body -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]

private lemma prepareBank_original_count_zero (geometry : Geometry)
    (event : Resource.Event (geometry.model G)) (none : ∀ dimension, .preparation dimension ≠ event)
    (path : (prepareBank geometry G).Path) :
    ResourcePool.count event ((prepareBank geometry G).resourcePool path) = 0 := by
  let trace := ZeroPreparation.eventTrace (AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1))
    geometry.oracleModel geometry.layout BitWord.model (ClassicalFiniteGroupOracle.model G)
  change ResourcePool.count event (ResourcePool.ofList trace) = 0
  rw [ResourcePool.count_ofList]
  apply List.count_eq_zero_of_not_mem
  intro member
  change event ∈ List.ofFn (fun wire : Fin geometry.qubitCount =>
    .preparation (geometry.layout.wire wire).dimension) at member
  obtain ⟨wire, equal⟩ := List.mem_ofFn.mp member
  exact none _ equal

private lemma prepareBank_quantumTime_zero (geometry : Geometry)
    (path : (prepareBank geometry G).Path) : (prepareBank geometry G).quantumTime path = 0 :=
  Circuit.quantumTime_prepareZero (gates := AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1))
    (oracles := geometry.oracleModel) (operations := BitWord.model)
    (classicalOracles := ClassicalFiniteGroupOracle.model G)
    (inputContext geometry G) ⟨3⟩ geometry.layout (bankFresh geometry G) (bankDisjoint geometry G)
    path

private lemma prepareBank_path_limits (source : KnownOrderProblem G)
    (path : (prepareBank (Geometry.ofProblem source) G).Path) :
    NativePathEnvelope source (prepareBank (Geometry.ofProblem source) G) path 0 0 0 := by
  let geometry := Geometry.ofProblem source
  let code := prepareBank geometry G
  have absent (event : Resource.Event (geometry.model G))
      (none : ∀ dimension, .preparation dimension ≠ event) :
      ResourcePool.count event (code.resourcePool path) = 0 :=
    prepareBank_original_count_zero geometry event none path
  exact NativePathEnvelope.zero source code path
    (absent (.oracle .ux) (fun _ impossible => by cases impossible))
    (absent (.gate .cnot) (fun _ impossible => by cases impossible))
    (absent (.gate .singleQubit) (fun _ impossible => by cases impossible))
    (fun coordinate => absent (.classicalQuery coordinate)
      (fun _ impossible => by cases impossible))
    (prepareBank_quantumTime_zero (G := G) geometry path)

private lemma emptyPath_limits (source : KnownOrderProblem G) {pre post : RuntimeCtx .quantum}
    (code : Circuit ((Geometry.ofProblem source).model G) pre post)
    (path : code.Path) (none : code.eventTrace path = []) (time : code.quantumTime path = 0) :
    NativePathEnvelope source code path 0 0 0 := by
  have zero (event : Resource.Event ((Geometry.ofProblem source).model G)) :
      ResourcePool.count event (code.resourcePool path) = 0 := by
    unfold Circuit.resourcePool
    rw [none, ResourcePool.ofList_nil, ResourcePool.count_zero]
  exact NativePathEnvelope.zero source code path (zero (.oracle .ux)) (zero (.gate .cnot))
    (zero (.gate .singleQubit)) (fun coordinate => zero (.classicalQuery coordinate)) time

private lemma readout_allocation_quiet (geometry : Geometry) (count : Nat)
    (path : (allocateReadouts geometry G count).Path) :
    (allocateReadouts geometry G count).eventTrace path = [] ∧
      (allocateReadouts geometry G count).quantumTime path = 0 := by
  let cells := MeasurementCells.allocate (model := geometry.model G) (bankContext geometry G) 2
    (measurements geometry count)
  have silent := MeasurementCells.allocate_eventTrace (model := geometry.model G)
    (bankContext geometry G) 2 (measurements geometry count) path.1
  have duration := MeasurementCells.allocate_depth (model := geometry.model G)
    (bankContext geometry G) 2 (measurements geometry count) Resource.Event.quantumDuration path.1
  constructor
  · change cells.eventTrace path.1 ++ [] = _
    rw [silent, List.nil_append]
  · change cells.depth Resource.Event.quantumDuration path.1 + 0 = _
    rw [duration, Nat.add_zero]

private lemma allocateReadouts_empty (source : KnownOrderProblem G)
    (path : (allocateReadouts (Geometry.ofProblem source) G
      (capacity (Geometry.ofProblem source))).Path) :
    NativePathEnvelope source (allocateReadouts (Geometry.ofProblem source) G
      (capacity (Geometry.ofProblem source))) path 0 0 0 := by
  let geometry := Geometry.ofProblem source
  let openCells := allocateReadouts geometry G (capacity geometry)
  have quiet := readout_allocation_quiet (G := G) geometry (capacity geometry) path
  exact emptyPath_limits source openCells path quiet.1 quiet.2

private lemma allocateResult_empty (source : KnownOrderProblem G)
    (path : (allocateResult (Geometry.ofProblem source) G).Path) :
    NativePathEnvelope source (allocateResult (Geometry.ofProblem source) G) path 0 0 0 := by
  let geometry := Geometry.ofProblem source
  let alloc := allocateResult geometry G
  exact emptyPath_limits source alloc path
    (RetainedCells.allocate_eventTrace (model := geometry.model G) (measured geometry G)
      (resultShapes geometry) path)
    (RetainedCells.allocate_depth (model := geometry.model G) (measured geometry G)
      (resultShapes geometry) Resource.Event.quantumDuration path)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
