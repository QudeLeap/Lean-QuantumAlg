/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import QuantumAlg.Core.Base.Accounting.Space.Binary
public import QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Execution
public import QuantumAlg.Core.Base.Accounting.Weighted
public import QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Execution
public import QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Scalar.Spec
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Scalar.Spec
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Parameters
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Run.State
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.BorrowedGuarantees
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.ScalarLedger
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.CapacitySpace
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.CommonCoordinates
import all QuantumAlg.Core.Base.Accounting.Space
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.ClassicalCounts
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Scalar
import all QuantumAlg.Core.Execution.Circuit.Weighted

/-! # Original scalar numbers on the supported paths of the fixed rational run -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution

noncomputable section

/-- The semiprime and its exact original geometry are specification-side data. -/
public def sourceWitness {N : Nat} (declared : NumberTheory.Factoring.SemiprimeFactorModel N) :
    RealTarget.CapacityInput.Witness (Nat.clog 2 N) :=
  ⟨N, declared, (by decide : 0 < 2).trans declared.modulus_gt_two,
    Nat.le_pow_clog Nat.one_lt_two N⟩

private abbrev scalarRun (N : Nat) (positive : 0 < Nat.clog 2 N) (η : Real) :=
  atTargetRun (Nat.clog 2 N) positive η

/-- Only the classical-operation allowance varies across the two statements. -/
@[expose] public def CoordinateBoundsAtClassicalLimit (N : Nat)
    (positive : 0 < Nat.clog 2 N) (η : Real)
    (limit : Nat) (path : (algorithm (Nat.clog 2 N) positive η).run.code.Path) : Prop :=
  let run := (algorithm (Nat.clog 2 N) positive η).run
  let count := repetitionCount (Nat.clog 2 N) η
  (∀ dimension : ℕ+,
    run.code.peakResidentSpace path (.quantumSystems dimension) ≤
      (if 2 = dimension then Scalar.qubits N else 0) ∧
    run.code.peakAuxiliarySpace path (.quantumSystems dimension) ≤
      (if 2 = dimension then Scalar.qubits N else 0)) ∧
  ResourcePool.count (model := RealTarget.executionModel (Nat.clog 2 N)) (.gate .toffoli)
    (run.code.resourcePool path) ≤ 0 ∧
  ResourcePool.count (model := RealTarget.executionModel (Nat.clog 2 N)) (.gate .cnot)
    (run.code.resourcePool path) ≤ count * Scalar.roundCnot N ∧
  ResourcePool.count (model := RealTarget.executionModel (Nat.clog 2 N)) (.gate .singleQubit)
    (run.code.resourcePool path) ≤ count * Scalar.roundSingleQubit N ∧
  run.code.quantumTime path ≤ Scalar.wholeRunDepth N count ∧
  (run.code.peakResidentSpace path .classicalBits ≤ Scalar.classicalBits N count ∧
    run.code.peakAuxiliarySpace path .classicalBits ≤ Scalar.classicalBits N count) ∧
  ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    (run.code.resourcePool path) ≤ limit

/-- The original sharper classical allowance at the exact input geometry. -/
@[expose] public def SevenCoordinateBounds (N : Nat)
    (positive : 0 < Nat.clog 2 N) (η : Real)
    (path : (algorithm (Nat.clog 2 N) positive η).run.code.Path) : Prop :=
  CoordinateBoundsAtClassicalLimit N positive η
    (Scalar.classicalOperations N (repetitionCount (Nat.clog 2 N) η)) path

/-- The supported classical allowance for an even semiprime includes two boundary operations. -/
public lemma classicalOperations_even {N : Nat}
    (large : 2 < N) (even : Even N) (count : Nat) :
    Scalar.classicalOperations N count = count * (46 * Nat.clog 2 N + 172) + 2 := by
  change Scalar.classicalOperations N count = count * (46 * modulusBits N + 172) + 2
  rw [Scalar.classicalOperations, Scalar.roundClassicalOperations_polynomial,
    ite_eq_left (show 2 < N ∧ Even N from ⟨large, even⟩)]

private lemma supported_counts_at_positive_count {N : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (positive : 0 < Nat.clog 2 N) (count : Nat) (countPositive : 0 < count)
    {Reference : Register}
    (original : OracleInput (RealTarget.executionModel (Nat.clog 2 N)).classicalOracles
      (RealTarget.CapacityInput.pre (Nat.clog 2 N)) Reference)
    (legal : RealTarget.CapacityInput.valid
      (RealTarget.CapacityInput.sourceEnvironment (sourceWitness declared))
      (sourceWitness declared) original.caller.localState) :
    let run := runAtCount (RealTarget.CapacityInput.pre (Nat.clog 2 N))
      (RealTarget.CapacityInput.noQuantum _)
      (Nat.clog 2 N) positive (RealTarget.CapacityInput.modulusRef _) count
    ∀ path, run.Supports (RealTarget.CapacityInput.sourceEnvironment (sourceWitness declared))
      Reference original.state path →
      ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (run.code.resourcePool path) ≤ Scalar.classicalOperations N count ∧
      run.code.depth (fun _ => 1) path ≤ Scalar.wholeRunDepth N count := by
  cases count with
  | zero => omega
  | succ before =>
      have represented := RealTarget.CapacityInput.supported_modulus (sourceWitness declared)
        (RealTarget.CapacityInput.sourceEnvironment (sourceWitness declared)) original legal
      exact supported_classical_and_depth (RealTarget.CapacityInput.pre _)
        (RealTarget.CapacityInput.noQuantum _)
        declared (RealTarget.CapacityInput.bounds (sourceWitness declared))
        (legal_width (witness := sourceWitness declared) rfl) positive
        (RealTarget.CapacityInput.modulusRef _) before original represented

/-- The original classical operation and unit-depth limits apply to the same supported path. -/
public lemma algorithm_supported_costs {N : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N) (positive : 0 < Nat.clog 2 N)
    (η : Real) {Reference : Register}
    (environment : (RealTarget.executionModel (Nat.clog 2 N)).Environment)
    (original : OracleInput (RealTarget.executionModel (Nat.clog 2 N)).classicalOracles
      (RealTarget.CapacityInput.pre (Nat.clog 2 N)) Reference)
    (legal : validInput environment (sourceWitness declared) original.caller.localState)
    (path : (algorithm (Nat.clog 2 N) positive η).run.code.Path)
    (supported : (algorithm (Nat.clog 2 N) positive η).run.Supports environment
      Reference original.state path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((algorithm (Nat.clog 2 N) positive η).run.code.resourcePool path) ≤
        Scalar.classicalOperations N (repetitionCount (Nat.clog 2 N) η) ∧
    (algorithm (Nat.clog 2 N) positive η).run.code.depth (fun _ => 1) path ≤
      Scalar.wholeRunDepth N (repetitionCount (Nat.clog 2 N) η) := by
  have nativeLegal := legal.2
  have matching :
      environment = RealTarget.CapacityInput.sourceEnvironment (sourceWitness declared) :=
    nativeLegal.1
  subst environment
  have positiveCount : 0 < repetitionCount (Nat.clog 2 N) η :=
    (by decide : 0 < 1).trans_le (le_max_left _ _)
  exact supported_counts_at_positive_count declared positive (repetitionCount (Nat.clog 2 N) η)
    positiveCount original nativeLegal path supported

/-- Both stored arms obey the original modulus-specific quantum time limit. -/
public lemma algorithm_quantumTime_allPaths (N : Nat) (positive : 0 < Nat.clog 2 N)
    (η : Real) (path : (algorithm (Nat.clog 2 N) positive η).run.code.Path) :
    (algorithm (Nat.clog 2 N) positive η).run.code.quantumTime path ≤
      Scalar.wholeRunDepth N (repetitionCount (Nat.clog 2 N) η) := by
  let w := Nat.clog 2 N
  let count := repetitionCount w η
  let run := scalarRun N positive η
  have pool := runAtCount_pool_le (RealTarget.CapacityInput.pre w)
    (RealTarget.CapacityInput.noQuantum w) w positive (RealTarget.CapacityInput.modulusRef w)
    count path
  have timed := Circuit.depth_le_weightedCount_of_pool_le run.code Resource.Event.quantumDuration
    (CapacityMachine.eventBudget w count) path pool
  rw [CapacityMachine.quantum_time_ledger] at timed
  have round : 10 * w ^ 2 + 5 * w + 1 ≤ Scalar.roundEvents N := by
    change 10 * modulusBits N ^ 2 + 5 * modulusBits N + 1 ≤ _
    rw [← native_quantum_round N]
    unfold Scalar.roundEvents
    omega
  exact timed.trans ((Nat.mul_le_mul_left count round).trans (by
    change count * Scalar.roundEvents N ≤ Scalar.qubits N + count * Scalar.roundEvents N + 2
    omega))

private lemma algorithm_coordinates_at_limit (N : Nat)
    (positive : 0 < Nat.clog 2 N) (η : Real) (limit : Nat)
    (path : (algorithm (Nat.clog 2 N) positive η).run.code.Path)
    (classicalBound : ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((algorithm (Nat.clog 2 N) positive η).run.code.resourcePool path) ≤ limit) :
    CoordinateBoundsAtClassicalLimit N positive η limit path := by
  let w := Nat.clog 2 N
  let count := repetitionCount w η
  have resident := SpacePool.binary_bank_peak_bounds (path_resident_le w positive count path)
  have auxiliary := SpacePool.binary_bank_peak_bounds (path_auxiliary_le w positive count path)
  have gates := runAtCount_gate_le (RealTarget.CapacityInput.pre w)
    (RealTarget.CapacityInput.noQuantum w) w positive
    (RealTarget.CapacityInput.modulusRef w) count path
  obtain ⟨cnot, single⟩ := scalar_native_round_counts N
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, classicalBound⟩
  · intro dimension
    exact ⟨resident.1 dimension,
      auxiliary.1 dimension⟩
  · exact (gates .toffoli).trans_eq (Nat.mul_zero _)
  · exact (gates .cnot).trans_eq (congrArg (count * ·) cnot.symm)
  · exact (gates .singleQubit).trans_eq (congrArg (count * ·) single.symm)
  · exact algorithm_quantumTime_allPaths N positive η path
  · exact ⟨resident.2,
      auxiliary.2⟩

/-- All stored paths obey the independent width-based classical limit and six original limits. -/
public lemma algorithm_allPaths_coordinates (N : Nat) (positive : 0 < Nat.clog 2 N)
    (wide : 2 ≤ Nat.clog 2 N) (η : Real)
    (path : (algorithm (Nat.clog 2 N) positive η).run.code.Path) :
    let w := Nat.clog 2 N
    CoordinateBoundsAtClassicalLimit N positive η
      (repetitionCount w η * (56 * w ^ 2 + 222 * w + 316) + 2) path := by
  let w := Nat.clog 2 N
  let count := repetitionCount w η
  have pool := runAtCount_pool_le (RealTarget.CapacityInput.pre w)
    (RealTarget.CapacityInput.noQuantum w) w positive (RealTarget.CapacityInput.modulusRef w)
    count path
  exact algorithm_coordinates_at_limit N positive η _ path
    ((ResourcePool.weightedCount_mono Resource.Event.classicalOperationWeight pool).trans
      (CapacityMachine.eventBudget_classical w count wide))

/-- Supported paths retain the sharper original parity-sensitive classical allowance. -/
public lemma algorithm_sevenCoordinates {N : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N) (positive : 0 < Nat.clog 2 N)
    (η : Real) {Reference : Register}
    (environment : (RealTarget.executionModel (Nat.clog 2 N)).Environment)
    (original : OracleInput (RealTarget.executionModel (Nat.clog 2 N)).classicalOracles
      (RealTarget.CapacityInput.pre (Nat.clog 2 N)) Reference)
    (legal : validInput environment (sourceWitness declared) original.caller.localState)
    (path : (algorithm (Nat.clog 2 N) positive η).run.code.Path)
    (supported : (algorithm (Nat.clog 2 N) positive η).run.Supports environment
      Reference original.state path) :
    SevenCoordinateBounds N positive η path :=
  algorithm_coordinates_at_limit N positive η _ path
    (algorithm_supported_costs declared positive η environment original legal path supported).1

end
end QuantumAlg.Factoring.ShorStyle.Rational
