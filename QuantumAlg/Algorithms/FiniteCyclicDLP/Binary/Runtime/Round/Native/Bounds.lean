/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Time
import all QuantumAlg.Core.Execution.Measurement.Sequence

/-! # Native gate and query multiplicities of the actual physical round -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (prepare : Circuit (geometry.model G) ctx ctx)
    (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (readouts : List (ZReadout ctx)) (scratch : CWriteRef ctx (.finite 2))

private lemma round_event_sum (event : Resource.Event (geometry.model G))
    (path : (roundWithPreparation prepare same qubits readouts scratch).Path) :
    ResourcePool.count event
      ((roundWithPreparation prepare same qubits readouts scratch).resourcePool path) =
      (ResourcePool.count event (prepare.resourcePool path.1.1) +
        ResourcePool.count event ((queryCode (G := G) same).resourcePool path.1.2)) +
        (ResourcePool.count event ((fourierCode (G := G) same).resourcePool path.2.1) +
          (ResourcePool.count event
            ((observeCode (G := G) (geometry := geometry) readouts).resourcePool
              path.2.2.1) +
            ResourcePool.count event
              ((clearCode (G := G) (geometry := geometry) qubits scratch).resourcePool
                path.2.2.2))) := by
  let query := queryCode (G := G) same
  let fourier := fourierCode (G := G) same
  let observe := observeCode (G := G) (geometry := geometry) readouts
  let clear := clearCode (G := G) (geometry := geometry) qubits scratch
  let first := prepare.seq query
  let finish := observe.seq clear
  let second := fourier.seq finish
  let leftPath : first.Path := path.1
  let rightPath : second.Path := path.2
  let finishPath : finish.Path := rightPath.2
  have start := Circuit.resourcePool_count_seq prepare query event leftPath
  have transform := Circuit.resourcePool_count_seq fourier finish event rightPath
  have done := Circuit.resourcePool_count_seq observe clear event finishPath
  exact (Circuit.resourcePool_count_seq first second event (leftPath, rightPath)).trans
    (congrArg₂ Nat.add start (transform.trans (congrArg (fun k => _ + k) done)))

private lemma query_round_pool (path : (queryCode (G := G) same).Path) :
    (queryCode (G := G) same).resourcePool path =
      ResourcePool.singleton (model := geometry.model G) (.oracle .ux) := by
  unfold Circuit.resourcePool queryCode
  change ResourcePool.ofList ((unitaryOfEqualWires geometry.layout ctx.quantumLayout same
    (oracleWord geometry)).eventTrace BitWord.model (ClassicalFiniteGroupOracle.model G)) = _
  rw [unitaryOfEqualWires_trace, oracleWord_eventTrace]
  rfl

private lemma fourier_round_pool (path : (fourierCode (G := G) same).Path) :
    (fourierCode (G := G) same).resourcePool path =
      (inverseFourierWord geometry).eventCost BitWord.model
        (ClassicalFiniteGroupOracle.model G) := by
  unfold Circuit.resourcePool fourierCode
  change ResourcePool.ofList ((unitaryOfEqualWires geometry.layout ctx.quantumLayout same
    (inverseFourierWord geometry)).eventTrace BitWord.model
      (ClassicalFiniteGroupOracle.model G)) = _
  rw [unitaryOfEqualWires_trace]
  exact UnitaryCircuit.ofList_eventTrace_eq_eventCost _ _ _

include qubits in
private lemma round_measure_pool
    (path : (observeCode (G := G) (geometry := geometry) readouts).Path) :
    (observeCode (G := G) (geometry := geometry) readouts).resourcePool path =
      readouts.length •
        ResourcePool.singleton (model := geometry.model G) (.measurement (2 : ℕ+)) :=
  Circuit.measurementSequence_qubit_resourcePool readouts (fun item _ => qubits item.wire) path

private lemma round_reset_native_le (event : Resource.Event (geometry.model G))
    (notMeasure : event ≠ .measurement (2 : ℕ+))
    (path : (clearCode (G := G) (geometry := geometry) qubits scratch).Path) :
    ResourcePool.count event
      ((clearCode (G := G) (geometry := geometry) qubits scratch).resourcePool path) ≤
      ctx.systemCount * (if .gate .singleQubit = event then 1 else 0) := by
  have bounded := ResourcePool.le_iff_count.mp
    (roundReset_pool_le (G := G) geometry qubits scratch path) event
  rw [ResourcePool.count_nsmul, ZReset.eventEnvelope, ResourcePool.count_add,
    ResourcePool.count_singleton_of_ne notMeasure 1, Nat.zero_add,
    ResourcePool.count_singleton] at bounded
  exact bounded

private lemma round_fourier_single (path : (fourierCode (G := G) same).Path) :
    ResourcePool.count (model := geometry.model G) (.gate .singleQubit)
      ((fourierCode (G := G) same).resourcePool path) =
      2 * (geometry.phaseWidth + 3 * geometry.phaseWidth.choose 2) := by
  rw [fourier_round_pool]
  rw [UnitaryCircuit.unitaryCircuit_event_count_classical_context]
  exact (inverseFourierWord_event_count geometry (.gate .singleQubit)).trans (by simp)

/-- Coordinates other than qubit measurement and a reset X are fully determined
before readout. The preparation and both unitary words remain visible. -/
private lemma round_count_before_readout (event : Resource.Event (geometry.model G))
    (notMeasure : event ≠ .measurement (2 : ℕ+)) (notSingle : event ≠ .gate .singleQubit)
    (path : (roundWithPreparation prepare same qubits readouts scratch).Path) :
    ResourcePool.count event
      ((roundWithPreparation prepare same qubits readouts scratch).resourcePool path) =
      ResourcePool.count event (prepare.resourcePool path.1.1) +
        (if .oracle .ux = event then 1 else 0) +
        ResourcePool.count event ((inverseFourierWord geometry).eventCost BitWord.model
          (ClassicalFiniteGroupOracle.model G)) := by
  have reset := round_reset_native_le (G := G) qubits scratch event notMeasure path.2.2.2
  rw [ite_eq_right (Ne.symm notSingle), Nat.mul_zero] at reset
  rw [round_event_sum, query_round_pool (G := G) same path.1.2,
    fourier_round_pool (G := G) same path.2.1,
    round_measure_pool (G := G) qubits readouts path.2.2.1,
    Nat.eq_zero_of_le_zero reset, ResourcePool.count_nsmul,
    ResourcePool.count_singleton_of_ne notMeasure, ResourcePool.count_singleton]
  simp only [Nat.mul_zero, Nat.add_zero]

/-- The actual preparation, readout, and reset contribute no additional quantum oracle calls. -/
lemma round_query_count
    (path : (roundWithPreparation prepare same qubits readouts scratch).Path)
    (prepNoQuery : ResourcePool.count (model := geometry.model G) (.oracle .ux)
      (prepare.resourcePool path.1.1) = 0) :
    ResourcePool.count (model := geometry.model G) (.oracle .ux)
      ((roundWithPreparation prepare same qubits readouts scratch).resourcePool path) = 1 := by
  rw [round_count_before_readout prepare same qubits readouts scratch
    (.oracle .ux) (by simp) (by simp) path,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context]
  rw [prepNoQuery]
  simp only [↓reduceIte, zero_add, Nat.add_eq_left]
  exact (inverseFourierWord_event_count geometry (.oracle .ux)).trans (by simp)

/-- Only the real two-bank preparation introduces word operations during a sample. -/
lemma round_classical_operation_count (coordinate : (geometry.model G).ClassicalCoordinate)
    (path : (roundWithPreparation prepare same qubits readouts scratch).Path) :
    ResourcePool.count (.classicalOperation (model := geometry.model G) coordinate)
      ((roundWithPreparation prepare same qubits readouts scratch).resourcePool path) =
      ResourcePool.count (.classicalOperation (model := geometry.model G) coordinate)
        (prepare.resourcePool path.1.1) := by
  rw [round_count_before_readout prepare same qubits readouts scratch
    (.classicalOperation coordinate) (by simp) (by simp) path,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context]
  simp

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
