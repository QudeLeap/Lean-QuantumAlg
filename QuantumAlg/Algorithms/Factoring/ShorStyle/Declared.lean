/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.ShorStyle.Specification
public import QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Scalar.Spec
public import QuantumAlg.Core.Base.Accounting.ClassicalWeight
public import QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Specification
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Solves
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Scalar.Space
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Scalar.Events
import all QuantumAlg.Core.Base.Depth.WeightedCost
import all QuantumAlg.Core.Base.Accounting.Context

/-!
# Resource coordinates for the declared-modulus Shor machine

The modulus and rational budget select this machine's stored code. The
uniform borrowed-input entry in ShorStyle.Endpoint has its own contract.
All observations below concern the same declared run, even when the failure
target is one.
-/

namespace QuantumAlg.Factoring.ShorStyle

noncomputable section

open Canonical.DeclaredSource.Runtime

/-- The actual source-calibrated execution initializes, samples, recovers, resets and packs once. -/
public def algorithm (N : Nat) (input : Canonical.Input N)
    (budget : FailureBudget) :
    Algorithm (executionModel N) pre (post N budget) (OutputShape N) :=
  Machine.algorithm pre pre_quantumWires N input budget

/-- Success, state restoration and resources for the declared modulus. -/
public lemma algorithm_solves (N : Nat)
    (input : Canonical.Input N) (budget : FailureBudget)
    (wellFormed : budget.WellFormed) :
    (algorithm N input budget).Solves (declaredProblem N input budget wellFormed) :=
  Machine.shorDeclared_machine_solves pre pre_quantumWires N input budget wellFormed

/-- The retry count of this machine is fixed by the original rational budget. -/
public def repetitionCount (N : Nat) (budget : FailureBudget) : Nat :=
  Canonical.retryCount N budget

private lemma declared_pool (N : Nat) (input : Canonical.Input N) (budget : FailureBudget)
    (path : (algorithm N input budget).run.code.Path) :
    (algorithm N input budget).run.code.resourcePool path ≤
      Machine.eventEnvelope N (repetitionCount N budget) :=
  Machine.code_pool_le pre pre_quantumWires N input (repetitionCount N budget) path

private lemma declared_count (N : Nat) (input : Canonical.Input N) (budget : FailureBudget)
    (path : (algorithm N input budget).run.code.Path) (event : Resource.Event (executionModel N)) :
    ResourcePool.count event ((algorithm N input budget).run.code.resourcePool path) ≤
      ResourcePool.count event (Machine.eventEnvelope N (repetitionCount N budget)) :=
  ResourcePool.le_iff_count.mp (declared_pool N input budget path) event

/-- The chronological bound includes initialization, all native work and the final output. -/
public lemma algorithm_wholeRunDepth (N : Nat)
    (input : Canonical.Input N) (budget : FailureBudget)
    (path : (algorithm N input budget).run.code.Path) :
    (algorithm N input budget).run.code.depth (fun _ => 1) path ≤
      Scalar.wholeRunDepth N (repetitionCount N budget) :=
  (Machine.code_depth_le pre pre_quantumWires N input (repetitionCount N budget)
    (fun _ => 1) path).trans
    (Scalar.machine_depth_scalar N (repetitionCount N budget))

/-- Every query coordinate is charged at most once per complete attempt. -/
public lemma algorithm_queryCount (N : Nat)
    (input : Canonical.Input N) (budget : FailureBudget)
    (path : (algorithm N input budget).run.code.Path)
    (coordinate : (executionModel N).OracleCoordinate) :
    ResourcePool.count (model := executionModel N) (.oracle coordinate)
      ((algorithm N input budget).run.code.resourcePool path) ≤ repetitionCount N budget :=
  (declared_count N input budget path (.oracle coordinate)).trans_eq
    (Scalar.machine_query_count N (repetitionCount N budget) coordinate)

/-- Only the initial bank is prepared, with its original system dimension. -/
public lemma algorithm_preparationCount (N : Nat)
    (input : Canonical.Input N) (budget : FailureBudget)
    (path : (algorithm N input budget).run.code.Path) (dimension : ℕ+) :
    ResourcePool.count (model := executionModel N) (.preparation dimension)
      ((algorithm N input budget).run.code.resourcePool path) ≤
        if 2 = dimension then Scalar.qubits N else 0 :=
  (declared_count N input budget path (.preparation dimension)).trans_eq
    (Scalar.machine_preparation_count N (repetitionCount N budget) dimension)

/-- Each attempt measures the phase register and the reusable bank. -/
public lemma algorithm_measurementCount (N : Nat)
    (input : Canonical.Input N) (budget : FailureBudget)
    (path : (algorithm N input budget).run.code.Path) (dimension : ℕ+) :
    ResourcePool.count (model := executionModel N) (.measurement dimension)
      ((algorithm N input budget).run.code.resourcePool path) ≤
        if 2 = dimension then repetitionCount N budget * Scalar.roundMeasurements N else 0 :=
  (declared_count N input budget path (.measurement dimension)).trans_eq
    (Scalar.machine_measurement_count N (repetitionCount N budget) dimension)

/-- Seven independent scalar observations on the same original factoring execution path. -/
@[expose] public def SevenCoordinateBounds (N : Nat)
    (input : Canonical.Input N) (budget : FailureBudget)
    (path : (algorithm N input budget).run.code.Path) : Prop :=
  (∀ dimension : ℕ+,
    ((algorithm N input budget).run.code.peakResidentSpace path (.quantumSystems dimension) ≤
      if 2 = dimension then Scalar.qubits N else 0) ∧
    ((algorithm N input budget).run.code.peakAuxiliarySpace path (.quantumSystems dimension) ≤
      if 2 = dimension then Scalar.qubits N else 0)) ∧
  ResourcePool.count (model := executionModel N) (.gate .toffoli)
    ((algorithm N input budget).run.code.resourcePool path) ≤ 0 ∧
  ResourcePool.count (model := executionModel N) (.gate .cnot)
    ((algorithm N input budget).run.code.resourcePool path) ≤
      repetitionCount N budget * Scalar.roundCnot N ∧
  ResourcePool.count (model := executionModel N) (.gate .singleQubit)
    ((algorithm N input budget).run.code.resourcePool path) ≤
      repetitionCount N budget * Scalar.roundSingleQubit N ∧
  (algorithm N input budget).quantumTime path ≤
    Scalar.wholeRunDepth N (repetitionCount N budget) ∧
  (((algorithm N input budget).run.code.peakResidentSpace path .classicalBits ≤
      Scalar.classicalBits N (repetitionCount N budget)) ∧
    ((algorithm N input budget).run.code.peakAuxiliarySpace path .classicalBits ≤
      Scalar.classicalBits N (repetitionCount N budget))) ∧
  ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    ((algorithm N input budget).run.code.resourcePool path) ≤
      Scalar.classicalOperations N (repetitionCount N budget)

/-- The same concrete path satisfies all seven original scalar limits. -/
public lemma algorithm_sevenCoordinates (N : Nat)
    (input : Canonical.Input N) (budget : FailureBudget)
    (path : (algorithm N input budget).run.code.Path) :
    SevenCoordinateBounds N input budget path := by
  let count := repetitionCount N budget
  have resident := Machine.code_resident_le pre pre_quantumWires N input count path
  have auxiliary := Machine.code_auxiliary_le pre pre_quantumWires N input count path
  have emptyR : pre.residentSpace = 0 := by funext axis; cases axis <;> rfl
  have emptyA : pre.auxiliarySpace = 0 := by funext axis; cases axis <;> rfl
  rw [emptyR, zero_add] at resident
  rw [emptyA, zero_add] at auxiliary
  have gates (g : AlgorithmGate.Coordinate) :=
    (declared_count N input budget path (.gate g)).trans_eq
      (Scalar.machine_gate_count N count g)
  have memory := Scalar.machine_classical_coordinate N count
  have time := ((algorithm N input budget).run.code.quantumTime_le_unitDepth path).trans
    (algorithm_wholeRunDepth N input budget path)
  refine ⟨?_, (gates .toffoli).trans_eq (Nat.mul_zero count), gates .cnot,
    gates .singleQubit, time, ⟨(resident _).trans_eq memory, (auxiliary _).trans_eq memory⟩,
    (ResourcePool.weightedCount_mono Resource.Event.classicalOperationWeight
      (declared_pool N input budget path)).trans (Scalar.machine_classical_operations_le N count)⟩
  intro dim
  have systems := Scalar.machine_quantum_coordinate N count dim
  exact ⟨(resident _).trans_eq systems, (auxiliary _).trans_eq systems⟩

end

end QuantumAlg.Factoring.ShorStyle
