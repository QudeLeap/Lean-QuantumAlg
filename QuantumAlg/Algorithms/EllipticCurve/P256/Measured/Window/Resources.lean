/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Algorithm
public import QuantumAlg.Core.Base.Accounting.Weighted
public import QuantumAlg.Core.Base.Accounting.ClassicalWeight
public import QuantumAlg.Core.Base.Accounting.Space
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Algorithm
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Circuit
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Space
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Work
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Retry.Work.QueryFloor
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Retry.QuantumCaps

/-! # Numeric resources of the common P-256 algorithm

The caller supplies one 2052-bit borrowed record. The allocated bank and
the checked destinations remain live across all retries. Each skipped retry
contributes no measurements. The bounds below cover every syntactic path.
-/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window.Resources

noncomputable section

open PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

attribute [local irreducible] Circuit.resourcePool Circuit.peakResidentSpace
  Circuit.peakAuxiliarySpace

private lemma caps : P256QuantumCaps algorithm.run.code :=
  (p256ScopedRetryRun_three_quantum_caps_with_input_width endpointPre endpointEmpty .empty
    endpointInput).2

/-- Both storage roles charge at most 854 actual qubits and no systems of another dimension. -/
public lemma run_quantumSystems_le
    (path : algorithm.run.code.Path) (dimension : ℕ+) :
    (algorithm.run.code.peakResidentSpace path) (.quantumSystems dimension) ≤
        (if (2 : ℕ+) = dimension then 854 else 0) ∧
      (algorithm.run.code.peakAuxiliarySpace path) (.quantumSystems dimension) ≤
        (if (2 : ℕ+) = dimension then 854 else 0) := by
  have bounds := endpoint_quantum_bounds path dimension
  exact ⟨bounds.1.le, bounds.2⟩

private lemma zero_counts {resident auxiliary : Nat} {dimension : ℕ+}
    (different : (2 : ℕ+) ≠ dimension)
    (bounds : resident ≤ (if (2 : ℕ+) = dimension then 854 else 0) ∧
      auxiliary ≤ (if (2 : ℕ+) = dimension then 854 else 0)) :
    resident = 0 ∧ auxiliary = 0 := by
  rw [ite_eq_right different] at bounds
  exact ⟨Nat.eq_zero_of_le_zero bounds.1, Nat.eq_zero_of_le_zero bounds.2⟩

/-- Every positive quantum dimension other than two has exactly zero peak occupancy. -/
public lemma run_nonQubit_zero
    (path : algorithm.run.code.Path) (dimension : ℕ+)
    (different : (2 : ℕ+) ≠ dimension) :
    (algorithm.run.code.peakResidentSpace path) (.quantumSystems dimension) = 0 ∧
      (algorithm.run.code.peakAuxiliarySpace path) (.quantumSystems dimension) = 0 :=
  zero_counts different (run_quantumSystems_le path dimension)

/-- Resident bits include the borrowed record. Auxiliary bits exclude it. -/
public lemma run_classicalBits_le
    (path : algorithm.run.code.Path) :
    (algorithm.run.code.peakResidentSpace path) .classicalBits ≤ 83914049 ∧
      (algorithm.run.code.peakAuxiliarySpace path) .classicalBits ≤ 83911997 :=
  endpoint_bit_bounds path

/-- The three native quantum gate ceilings belong to every complete actual public path. -/
public lemma run_native_le
    (path : algorithm.run.code.Path) (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model)
      (.gate coordinate) (algorithm.run.code.resourcePool path) ≤
      match coordinate with
      | .toffoli => 99272733288
      | .cnot => 81134896044
      | .singleQubit => 25700867624 := by
  cases coordinate with
  | toffoli => exact caps.toffoli path
  | cnot => exact caps.cnot path
  | singleQubit => exact caps.singleQubit path

/-- The query cost alone gives a per-attempt floor on the same measured path. The count
excludes retries that were skipped after an earlier successful verification. -/
public lemma run_measured_query_floor (path : algorithm.run.code.Path) :
    ∃ used ≤ 2, ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model)
      (.measurement (2 : ℕ+)) (algorithm.run.code.resourcePool path) = (used + 1) * 71526 ∧
      (used + 1) * 3435267972 ≤ ResourcePool.weightedCount
        Resource.Event.classicalOperationWeight (algorithm.run.code.resourcePool path) :=
  scoped_measured_query_floor endpointPre endpointEmpty .empty endpointInput path

/-- The first attempt and final cleanup together cost one complete measurement allowance.
Each paid retry contributes the same amount. -/
public lemma run_measurement_count (path : algorithm.run.code.Path) :
    ∃ used ≤ 2, ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model)
      (.measurement (2 : ℕ+)) (algorithm.run.code.resourcePool path) = (used + 1) * 71526 := by
  obtain ⟨used, le, counted, _⟩ := run_measured_query_floor path
  exact ⟨used, le, counted⟩

/-- In particular the common procedure stays inside the original measurement ceiling. -/
public lemma run_measurement_le (path : algorithm.run.code.Path) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model)
      (.measurement (2 : ℕ+)) (algorithm.run.code.resourcePool path) ≤ 215432 :=
  caps.measurements path

/-- The bank is prepared only at the start of the first attempt. -/
public lemma run_preparation_le (path : algorithm.run.code.Path) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model)
      (.preparation (2 : ℕ+)) (algorithm.run.code.resourcePool path) ≤ 854 :=
  caps.preparations path

/-- The same complete public path retains the independently proved quantum-time ceiling. -/
public lemma run_quantumTime_le
    (path : algorithm.run.code.Path) :
    algorithm.run.code.quantumTime path ≤ 171185448791 :=
  caps.quantumTime path

/-- This bound also includes the small-order scan on syntactic paths. -/
public lemma run_classicalOperations_le (path : algorithm.run.code.Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (algorithm.run.code.resourcePool path) ≤ 19553159270 :=
  endpoint_all_path_work path

/-- Seven numeric coordinates of one complete actual public window execution. -/
@[expose] public def SevenCoordinateBounds
    (path : algorithm.run.code.Path) : Prop :=
  (∀ dimension : ℕ+,
    (algorithm.run.code.peakResidentSpace path) (.quantumSystems dimension) ≤
        (if (2 : ℕ+) = dimension then 854 else 0) ∧
      (algorithm.run.code.peakAuxiliarySpace path) (.quantumSystems dimension) ≤
        (if (2 : ℕ+) = dimension then 854 else 0)) ∧
  ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model) (.gate .toffoli)
      (algorithm.run.code.resourcePool path) ≤ 99272733288 ∧
  ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model) (.gate .cnot)
      (algorithm.run.code.resourcePool path) ≤ 81134896044 ∧
  ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model)
      (.gate .singleQubit)
      (algorithm.run.code.resourcePool path) ≤ 25700867624 ∧
  algorithm.run.code.quantumTime path ≤ 171185448791 ∧
  ((algorithm.run.code.peakResidentSpace path) .classicalBits ≤ 83914049 ∧
    (algorithm.run.code.peakAuxiliarySpace path) .classicalBits ≤ 83911997) ∧
  ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (algorithm.run.code.resourcePool path) ≤ 19553159270

/-- All seven bounds concern the same actual run and full Path, without input assumptions. -/
public lemma run_sevenCoordinates
    (path : algorithm.run.code.Path) : SevenCoordinateBounds path :=
  ⟨run_quantumSystems_le path, run_native_le path .toffoli,
    run_native_le path .cnot, run_native_le path .singleQubit,
    run_quantumTime_le path, run_classicalBits_le path, run_classicalOperations_le path⟩

end

end QuantumAlg.EllipticCurve.P256.Measured.Window.Resources
