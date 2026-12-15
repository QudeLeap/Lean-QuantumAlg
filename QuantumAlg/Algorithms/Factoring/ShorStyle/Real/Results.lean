/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import QuantumAlg.Core.Base.Accounting.Space.Binary
public import QuantumAlg.Algorithms.Factoring.ShorStyle.Real
public import QuantumAlg.Core.Base.Accounting.ClassicalWeight
public import QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput.Space
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Scalar
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Coordinates
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.ClassicalCounts

/-! # Observable consequences of the actual stored-input real-target Shor algorithm -/

namespace QuantumAlg.Factoring.ShorStyle.RealTarget

open Canonical.DeclaredSource.Runtime Execution

noncomputable section

/-- The original unknown factor data describe a legal supplied modulus at this capacity. -/
public def factorWitness (width N : Nat) (factors : NumberTheory.Factoring.SemiprimeFactorModel N)
    (modulusPositive : 0 < N) (fits : N ≤ 2 ^ width) : CapacityInput.Witness width :=
  ⟨N, factors, modulusPositive, fits⟩

/-- The fixed declared service and actual caller modulus characterize the permitted inputs. -/
public lemma source_valid (width : Nat) (positive : 0 < width) (η : Real) (targetPositive : 0 < η)
    (environment : (executionModel width).Environment) (witness : CapacityInput.Witness width)
    (state : ExecutionState (Store (CapacityInput.pre width)) (CapacityInput.pre width).register)
    (granted : environment = CapacityInput.sourceEnvironment witness)
    (stored : ∀ store, 0 < (state.block store).mass →
      (store.read (CapacityInput.modulusRef width)).toNat = witness.modulus) :
    (problem width η positive targetPositive).valid environment witness state :=
  ⟨granted, stored⟩

/-- Any correctly represented borrowed modulus and normalized reference extension is admitted. -/
public lemma source_admits (width : Nat) (positive : 0 < width) (η : Real) (targetPositive : 0 < η)
    (environment : (executionModel width).Environment) (witness : CapacityInput.Witness width)
    {Reference : Register}
    (input : OracleInput (executionModel width).classicalOracles
      (CapacityInput.pre width) Reference)
    (valid : CapacityInput.valid environment witness input.caller.localState) :
    (problem width η positive targetPositive).Admits environment witness input :=
  ⟨valid, trivial⟩

/-- No additional initialization is required beyond the same actual admitted caller and service. -/
public lemma source_initialized (width : Nat) (positive : 0 < width) (η : Real)
    (targetPositive : 0 < η)
    (environment : (executionModel width).Environment) (witness : CapacityInput.Witness width)
    {Reference : Register}
    (input : OracleInput (executionModel width).classicalOracles
      (CapacityInput.pre width) Reference) :
    (problem width η positive targetPositive).initialization environment witness input.localState :=
  trivial

/-- The public probability requirement is exactly one minus the requested target. -/
public lemma shorReal_problem_successLB (width : Nat) (positive : 0 < width) (η : Real)
    (targetPositive : 0 < η)
    (environment : (executionModel width).Environment)
    (witness : CapacityInput.Witness width) :
    ((problem width η positive targetPositive).successLB environment witness).value =
      ENNReal.ofReal (1 - η) := rfl

/-- All obligations are discharged on the one named real-target stored-input algorithm. -/
public lemma algorithm_solves (width : Nat) (positive : 0 < width)
    (η : Real) (targetPositive : 0 < η) :
    (algorithm width positive η).Solves (problem width η positive targetPositive) :=
  complete_correct width η positive targetPositive

/-- The actual public capacity and failure target fix the logarithmic attempt count. -/
@[expose] public def repetitionCount (width : Nat) (η : Real) : Nat :=
  ⌈Real.log η / Real.log (1 - 1 / (48 * (width : Real)) : Real)⌉₊

/-- The source floor at the supplied capacity appears directly in the exact count. -/
public lemma shorReal_repetitionCount_eq (width : Nat) (η : Real) :
    repetitionCount width η =
      ⌈Real.log η / Real.log (1 - 1 / (48 * (width : Real)) : Real)⌉₊ := rfl

/-- A unit target selects zero physical attempts. -/
public lemma shorReal_repetitionCount_one (width : Nat) (positive : 0 < width) :
    repetitionCount width 1 = 0 :=
  CapacityCalibration.shorCount_zero_of_one_le positive le_rfl

/-- The unit-target execution still pays the actual clear and the terminal pack. -/
public lemma shorReal_zero_classicalOperations (width : Nat) (positive : 0 < width)
    (path : (algorithm width positive 1).run.code.Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((algorithm width positive 1).run.code.resourcePool path) = 2 := by
  let caller := CapacityInput.pre width
  let noQuantum := CapacityInput.noQuantum width
  let modulus := CapacityInput.modulusRef width
  let actual := fun count => CapacityMachine.runAtCount caller noQuantum width positive modulus
    count
  have empty (count : Nat) (same : count = 0) (selected : (actual count).code.Path) :
      ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        ((actual count).code.resourcePool selected) = 2 := by
    subst count
    exact CapacityZero.path_classical_operations caller noQuantum width positive selected
  exact empty _ (shorReal_repetitionCount_one width positive) path

private lemma algorithm_pool (width : Nat) (positive : 0 < width) (η : Real)
    (path : (algorithm width positive η).run.code.Path) :
    (algorithm width positive η).run.code.resourcePool path ≤
      CapacityMachine.eventBudget width (repetitionCount width η) :=
  CapacityMachine.runAtCount_pool_le (CapacityInput.pre width) (CapacityInput.noQuantum width)
    width positive (CapacityInput.modulusRef width) (repetitionCount width η) path

/-- Every actual path queries the one declared modular exponentiation at most once per attempt. -/
public lemma algorithm_queryCount (width : Nat) (positive : 0 < width) (η : Real)
    (path : (algorithm width positive η).run.code.Path)
    (coordinate : (executionModel width).OracleCoordinate) :
    ResourcePool.count (model := executionModel width) (.oracle coordinate)
      ((algorithm width positive η).run.code.resourcePool path) ≤ repetitionCount width η := by
  change Canonical.DeclaredSource.Coordinate at coordinate
  cases coordinate
  exact ((ResourcePool.le_iff_count.mp (algorithm_pool width positive η path)) _).trans_eq
    (CapacityMachine.eventBudget_queries width (repetitionCount width η))

/-- Preparation uses only the original binary bank at the chosen source capacity. -/
public lemma algorithm_preparationCount (width : Nat) (positive : 0 < width) (η : Real)
    (path : (algorithm width positive η).run.code.Path) (dimension : ℕ+) :
    ResourcePool.count (model := executionModel width) (.preparation dimension)
      ((algorithm width positive η).run.code.resourcePool path) ≤
        if 2 = dimension then 3 * width else 0 :=
  ((ResourcePool.le_iff_count.mp (algorithm_pool width positive η path)) _).trans_eq
    (CapacityMachine.eventBudget_preparations width (repetitionCount width η) dimension)

/-- Both native phase readout and physical bank reset measure the original binary systems. -/
public lemma algorithm_measurementCount (width : Nat) (positive : 0 < width) (η : Real)
    (path : (algorithm width positive η).run.code.Path) (dimension : ℕ+) :
    ResourcePool.count (model := executionModel width) (.measurement dimension)
      ((algorithm width positive η).run.code.resourcePool path) ≤
        if 2 = dimension then repetitionCount width η * (5 * width) else 0 :=
  ((ResourcePool.le_iff_count.mp (algorithm_pool width positive η path)) _).trans_eq
    (CapacityMachine.eventBudget_measurements width (repetitionCount width η) dimension)

/-- The public conservative time ceiling retains the source-width arithmetic. -/
@[expose] public def shorRealQuantumTimeCeiling (width count : Nat) : Nat :=
  3 * width + count * (66 * width ^ 2 + 232 * width + 317) + 2

/-- The independent problem's time ceiling uses the same actual count. -/
public lemma shorReal_problem_quantumTimeLimit_le (width : Nat) (positive : 0 < width) (η : Real)
    (targetPositive : 0 < η) :
    (problem width η positive targetPositive).quantumTimeLimit ≤
      shorRealQuantumTimeCeiling width (repetitionCount width η) :=
  le_rfl

/-- The zero-round formula retains the original prefix allowance. -/
public lemma shorRealQuantumTimeCeiling_zero_count (width : Nat) :
    shorRealQuantumTimeCeiling width 0 = 3 * width + 2 := by
  simp [shorRealQuantumTimeCeiling]

/-- The same supported program retains each original classical and native quantum bound. -/
@[expose] public def SevenCoordinateBounds (width : Nat) (positive : 0 < width) (η : Real)
    (path : (algorithm width positive η).run.code.Path) : Prop :=
  let actual := algorithm width positive η
  let count := repetitionCount width η
  let events := actual.run.code.resourcePool path
  let resident := actual.run.code.peakResidentSpace path
  let auxiliary := actual.run.code.peakAuxiliarySpace path
  let bits := count * (22 * width + 1) + 70 * width + 42
  (∀ dimension : ℕ+, (resident (.quantumSystems dimension) ≤
    if 2 = dimension then 3 * width else 0) ∧
    (auxiliary (.quantumSystems dimension) ≤ if 2 = dimension then 3 * width else 0)) ∧
  ResourcePool.count (model := executionModel width) (.gate AlgorithmGate.Coordinate.toffoli)
    events ≤ 0 ∧
  ResourcePool.count (model := executionModel width) (.gate AlgorithmGate.Coordinate.cnot)
    events ≤ count * (4 * width ^ 2 + width) ∧
  ResourcePool.count (model := executionModel width) (.gate AlgorithmGate.Coordinate.singleQubit)
    events ≤ count * (6 * width ^ 2 + 4 * width) ∧
  actual.quantumTime path ≤ shorRealQuantumTimeCeiling width count ∧
  (resident .classicalBits ≤ bits ∧ auxiliary .classicalBits ≤ bits) ∧
  ResourcePool.weightedCount Resource.Event.classicalOperationWeight events ≤
    count * (56 * width ^ 2 + 222 * width + 316) + 2

/-- The literal peak, quantum time and charged classical trace share one actual execution path. -/
public lemma algorithm_sevenCoordinates (width : Nat) (positive : 0 < width) (legal : 2 ≤ width)
    (η : Real) (path : (algorithm width positive η).run.code.Path) :
    SevenCoordinateBounds width positive η path := by
  let count := repetitionCount width η
  have resident := SpacePool.binary_bank_peak_bounds
    (CapacityInput.path_resident_le width positive η path)
  have auxiliary := SpacePool.binary_bank_peak_bounds
    (CapacityInput.path_auxiliary_le width positive η path)
  have pool := algorithm_pool width positive η path
  have counted := ResourcePool.le_iff_count.mp pool
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro dimension
    exact ⟨resident.1 dimension,
      auxiliary.1 dimension⟩
  · exact (counted _).trans_eq (by
      rw [CapacityMachine.eventBudget_gates width count AlgorithmGate.Coordinate.toffoli]
      simp)
  · exact (counted _).trans_eq
      (CapacityMachine.eventBudget_gates width count AlgorithmGate.Coordinate.cnot)
  · exact (counted _).trans_eq
      (CapacityMachine.eventBudget_gates width count AlgorithmGate.Coordinate.singleQubit)
  · exact CapacityMachine.runAtCount_quantumTime_le (CapacityInput.pre width)
      (CapacityInput.noQuantum width) width positive (CapacityInput.modulusRef width) count path
  · exact ⟨resident.2,
      auxiliary.2⟩
  · exact (ResourcePool.weightedCount_mono Resource.Event.classicalOperationWeight pool).trans
      (CapacityMachine.eventBudget_classical width count legal)

/-- The actual serial unit-duration trace includes initialization and every native round. -/
public lemma algorithm_wholeRunDepth (width : Nat) (positive : 0 < width) (legal : 2 ≤ width)
    (η : Real) (path : (algorithm width positive η).run.code.Path) :
    (algorithm width positive η).run.code.depth (fun _ => 1) path ≤
      shorRealQuantumTimeCeiling width (repetitionCount width η) :=
  CapacityMachine.runAtCount_unitDepth_le (CapacityInput.pre width)
    (CapacityInput.noQuantum width) width positive legal (CapacityInput.modulusRef width)
    (repetitionCount width η) path

end

end QuantumAlg.Factoring.ShorStyle.RealTarget
