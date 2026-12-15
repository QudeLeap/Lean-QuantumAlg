/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.RSA
public import QuantumAlg.Algorithms.Factoring.RSA.Results.KeyGeneration
public import QuantumAlg.Algorithms.Factoring.RSA.ScalarBounds
public import QuantumAlg.Core.Base.Model
public import QuantumAlg.Core.Base.Accounting.ClassicalWeight
public import QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Algorithms.Factoring.RSA
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Empty
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Borrowed.Run
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.AllPath
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.AllPath.QuantumLedger
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.AllPath.ClassicalLedger
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Events
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.GateBudget
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Endpoint
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.EventCount
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Resources
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.ClassicalPool
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.ClassicalPool.Counts
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.OddTime
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Pool
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Space
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Space.Arithmetic
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Time
import all QuantumAlg.Algorithms.Factoring.RSA.ScalarBounds

/-! # The actual borrowed-modulus RSA program and its public scalar projections -/

namespace QuantumAlg.Factoring.RSA

open Execution EkeraHastadStyle.Canonical Measured.Runtime

noncomputable section

/-- The canonical caller has the one borrowed input of the implemented width. -/
public abbrev caller (N : Nat) : RuntimeCtx .quantum :=
  let empty : RuntimeCtx .quantum := .empty
  empty.addBorrowedInput empty.canonicalFreshKey (.unsignedWord (Nat.clog 2 (N + 1) + 1))
    (by decide)

/-- The same stored-input program at any finite number of actual attempts. -/
public def algorithmAtCount [Configuration] (N count : Nat) :
    Algorithm (.quantum AlgorithmGate.model .empty BitWord.model .empty) (caller N)
      (outputContext (caller N) (by rfl) N count) (LatticeBatchRecoveryOutput.OutputShape N) :=
  storedAlgorithm .empty rfl N count

/-- The actual algorithm at the source's original real failure target. -/
public def algorithm [Configuration] (N : Nat) (η : Real) :
    Algorithm (.quantum AlgorithmGate.model .empty BitWord.model .empty) (caller N)
      (outputContext (caller N) (by rfl) N (NativeFiniteRetry.Calibration.retryCount η))
      (LatticeBatchRecoveryOutput.OutputShape N) :=
  algorithmAtCount N (NativeFiniteRetry.Calibration.retryCount η)

/-- Legal inputs carry their modulus in the borrowed word on every positive input block. -/
public def admitsModulus (N : Nat) {Reference : Register}
    (input : OracleInput .empty (caller N) Reference) : Prop :=
  ∀ entry, 0 < (input.state.block entry).mass →
    (entry.1.read (borrowedModulus .empty N)).toNat = N

/-- All public RSA results follow from the same named stored-input candidate. -/
public lemma algorithm_solves (N additionalMembers : Nat) (members : 14 ≤ additionalMembers)
    (η : Real) (positive : 0 < η) (small : η < 1) :
    letI : Configuration := ⟨additionalMembers, members⟩
    Algorithm.Solves (algorithm N η) (problem N additionalMembers members η positive small) :=
  solves_literal N additionalMembers members η positive small

/-- Seven independently derived scalar bounds on the same actual path. -/
public structure CoordinateLimits where
  /-- Resident two-level quantum systems. -/
  qubits : Nat
  /-- Native Toffoli gate instances. -/
  toffoli : Nat
  /-- Native controlled-X gate instances. -/
  cnot : Nat
  /-- Native single-qubit gate instances. -/
  singleQubit : Nat
  /-- Quantum computation time of the whole path. -/
  quantumTime : Nat
  /-- Total resident classical storage. -/
  residentClassicalBits : Nat
  /-- Auxiliary classical storage. -/
  auxiliaryClassicalBits : Nat
  /-- Actual paid classical operations. -/
  classicalOperations : Nat

/-- The mathematical key only provides the original specification witness. -/
public def factorWitness {N : Nat} (additionalMembers : Nat) (members : 14 ≤ additionalMembers)
    (η : Real) (positive : 0 < η) (small : η < 1) (key : GoodKeyModel N) :
    (problem N additionalMembers members η positive small).Witness :=
  key

/-- The initialized caller holds the prescribed modulus on each nonzero local input block. -/
public def admitsLocalModulus (N : Nat) {Reference : Register}
    (input : OracleInput .empty (caller N) Reference) : Prop :=
  admitsBorrowedModulus .empty N input.localState

/-- Every original good key supplies a valid specification for the borrowed-input problem. -/
public lemma source_valid {N : Nat} (additionalMembers : Nat) (members : 14 ≤ additionalMembers)
    (η : Real) (positive : 0 < η) (small : η < 1) (key : GoodKeyModel N)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment)
    {Reference : Register} (original : OracleInput .empty (caller N) Reference) :
    (problem N additionalMembers members η positive small).valid environment
      (factorWitness additionalMembers members η positive small key) original.caller.localState :=
  trivial

/-- A nonempty batch schedule requires the actual borrowed modulus in the caller. -/
public lemma source_initialized {N : Nat} (additionalMembers : Nat)
    (members : 14 ≤ additionalMembers) (η : Real) (positive : 0 < η) (small : η < 1)
    (key : GoodKeyModel N)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment)
    {Reference : Register} (original : OracleInput .empty (caller N) Reference)
    (admitted : NativeFiniteRetry.Calibration.retryCount η ≠ 0 → admitsLocalModulus N original) :
    (problem N additionalMembers members η positive small).initialization environment
      (factorWitness additionalMembers members η positive small key) original.localState :=
  admitted

private lemma canonical_problemSpace_eq (N additionalMembers : Nat)
    (members : 14 ≤ additionalMembers) (η : Real) (positive : 0 < η) (small : η < 1) :
    letI : Configuration := ⟨additionalMembers, members⟩
    let count := NativeFiniteRetry.Calibration.retryCount η
    let resources := (problem N additionalMembers members η positive small).resources
    resources.resident = (caller N).residentSpace + runtimeSpaceLimit N count ∧
      resources.auxiliary = (caller N).auxiliarySpace + runtimeSpaceLimit N count := by
  let configuration : Configuration := ⟨additionalMembers, members⟩
  let count := NativeFiniteRetry.Calibration.retryCount η
  exact ⟨(canonical_resident_eq_arithmetic N count).symm,
    (canonical_auxiliary_eq_arithmetic N count).symm⟩

/-- The resident classical budget includes the borrowed modulus and the finite-count allowance. -/
public lemma problem_resident_classicalBits (N additionalMembers : Nat)
    (members : 14 ≤ additionalMembers) (η : Real) (positive : 0 < η) (small : η < 1) :
    letI : Configuration := ⟨additionalMembers, members⟩
    (problem N additionalMembers members η positive small).resources.resident .classicalBits =
      (caller N).residentSpace .classicalBits +
        classicalBitBoundAtCount N (NativeFiniteRetry.Calibration.retryCount η) :=
  congrFun (canonical_problemSpace_eq N additionalMembers members η positive small).1 .classicalBits

/-- Auxiliary storage includes only the caller's auxiliary cells and the additional allowance. -/
public lemma problem_auxiliary_classicalBits (N additionalMembers : Nat)
    (members : 14 ≤ additionalMembers) (η : Real) (positive : 0 < η) (small : η < 1) :
    letI : Configuration := ⟨additionalMembers, members⟩
    (problem N additionalMembers members η positive small).resources.auxiliary .classicalBits =
      (caller N).auxiliarySpace .classicalBits +
        classicalBitBoundAtCount N (NativeFiniteRetry.Calibration.retryCount η) :=
  congrFun (canonical_problemSpace_eq N additionalMembers members η positive small).2 .classicalBits

/-- Resident quantum space uses the independent bound for the single recycled bank. -/
public lemma problem_resident_qubits (N additionalMembers : Nat)
    (members : 14 ≤ additionalMembers) (η : Real) (positive : 0 < η) (small : η < 1) :
    letI : Configuration := ⟨additionalMembers, members⟩
    (problem N additionalMembers members η positive small).resources.resident
      (.quantumSystems 2) =
      (caller N).residentSpace (.quantumSystems 2) +
        qubitBoundAtCount N (NativeFiniteRetry.Calibration.retryCount η) :=
  congrFun (canonical_problemSpace_eq N additionalMembers members η positive small).1
    (.quantumSystems 2)

/-- The same recycled bank determines the separate auxiliary quantum coordinate. -/
public lemma problem_auxiliary_qubits (N additionalMembers : Nat)
    (members : 14 ≤ additionalMembers) (η : Real) (positive : 0 < η) (small : η < 1) :
    letI : Configuration := ⟨additionalMembers, members⟩
    (problem N additionalMembers members η positive small).resources.auxiliary
      (.quantumSystems 2) =
      (caller N).auxiliarySpace (.quantumSystems 2) +
        qubitBoundAtCount N (NativeFiniteRetry.Calibration.retryCount η) :=
  congrFun (canonical_problemSpace_eq N additionalMembers members η positive small).2
    (.quantumSystems 2)

/-- The admitted physical run has independently derived event, time and space coordinates. -/
public def supportedCoordinateLimitsAtCount [Configuration] (N count : Nat) : CoordinateLimits where
  qubits := ((caller N).residentSpace + runtimeSpaceLimit N count) (.quantumSystems 2)
  toffoli := gateCountBoundAtCount N count .toffoli
  cnot := gateCountBoundAtCount N count .cnot
  singleQubit := gateCountBoundAtCount N count .singleQubit
  quantumTime := quantumTimeBoundAtCount N count
  residentClassicalBits := ((caller N).residentSpace + runtimeSpaceLimit N count) .classicalBits
  auxiliaryClassicalBits := ((caller N).auxiliarySpace + runtimeSpaceLimit N count) .classicalBits
  classicalOperations := classicalOperationBoundAtCount N count

/-- Seven independently derived coordinates evaluated on the same supplied code and path. -/
public structure SevenCoordinateBoundsOn {pre post : RuntimeCtx .quantum}
    (code : Circuit (.quantum AlgorithmGate.model .empty BitWord.model .empty) pre post true)
    (limits : CoordinateLimits) (path : code.Path) : Prop where
  /-- Peak resident two-level systems. -/
  qubits : code.peakResidentSpace path (.quantumSystems 2) ≤ limits.qubits
  /-- Actual native Toffolis. -/
  toffoli : ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
    (.gate AlgorithmGate.Coordinate.toffoli) (code.resourcePool path) ≤ limits.toffoli
  /-- Actual native CNOTs. -/
  cnot : ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
    (.gate AlgorithmGate.Coordinate.cnot) (code.resourcePool path) ≤ limits.cnot
  /-- Actual native single-qubit gates. -/
  singleQubit :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
      (.gate AlgorithmGate.Coordinate.singleQubit) (code.resourcePool path) ≤ limits.singleQubit
  /-- Actual quantum duration. -/
  quantumTime : code.quantumTime path ≤ limits.quantumTime
  /-- Separate peak resident and auxiliary storage. -/
  classicalBits : code.peakResidentSpace path .classicalBits ≤ limits.residentClassicalBits ∧
    code.peakAuxiliarySpace path .classicalBits ≤ limits.auxiliaryClassicalBits
  /-- Paid classical operations distinct from the quantum coordinates. -/
  classicalOperations : ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    (code.resourcePool path) ≤ limits.classicalOperations

/-- Finite-count specialization of the common physical observation. -/
public abbrev SupportedSevenCoordinateBoundsAtCount [Configuration] (N count : Nat) :=
  SevenCoordinateBoundsOn (algorithmAtCount N count).run.code
    (supportedCoordinateLimitsAtCount N count)

/-- Every supported path on a legal input has seven bounds, including for exceptional keys. -/
public lemma algorithmAtCount_supportedSevenCoordinates [Configuration] {N : Nat}
    (specification : Input N) (largeWidth : 5 ≤ Nat.clog 2 (N + 1)) (odd : Odd N)
    (count : Nat)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment)
    {Reference : Register} (input : OracleInput .empty (caller N) Reference)
    (admitted : count ≠ 0 → admitsModulus N input)
    (path : (algorithmAtCount N count).run.code.Path)
    (supported : (algorithmAtCount N count).run.Supports environment Reference input.state path) :
    SupportedSevenCoordinateBoundsAtCount N count path := by
  let empty : RuntimeCtx .quantum := .empty
  let nonQuantum := borrowedContext_empty empty rfl N
  let modulus := borrowedModulus empty N
  have width : 5 ≤ arithmeticBits N := largeWidth
  have spaces := run_space (caller N) nonQuantum N modulus specification count path
  have time : (algorithmAtCount N count).run.code.quantumTime path ≤
      quantumTimeBoundAtCount N count := by
    apply LE.le.trans_eq _ (operativeTime_eq_literal N count)
    cases count with
    | zero =>
        exact Nat.le_refl 0
    | succ earlier =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact positive_supported_odd_time (caller N) nonQuantum N modulus specification environment
          width odd earlier input.state (admitted (Nat.succ_ne_zero earlier)) path supported
  have gates (coordinate : AlgorithmGate.Coordinate) :
      ResourcePool.count (.gate coordinate : Resource.Event Model)
        ((algorithmAtCount N count).run.code.resourcePool path) ≤
          gateCountBoundAtCount N count coordinate := by
    cases count with
    | zero =>
        have none := NativeRetryEmpty.code_pool (caller N) N path
        change ResourcePool.count (.gate coordinate : Resource.Event Model)
          ((NativeRetryEmpty.code (caller N) N).resourcePool path) ≤ _
        rw [none]
        exact Nat.zero_le _
    | succ earlier =>
        let run := algorithmAtCount N (earlier + 1)
        let selected : run.run.code.Path := path
        have onPool : quantumPool run.run.code selected ≤
            positiveQuantumBudget N (earlier + 1) :=
          positive_supported_odd_pool_le (caller N) nonQuantum N modulus specification environment
            width odd earlier input.state
            (admitted (Nat.succ_ne_zero earlier)) selected supported
        exact (gateCount_projected coordinate run.run.code selected).symm.trans_le
          (ResourcePool.le_iff_count.mp onPool (.gate coordinate))
  have classical : ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((algorithmAtCount N count).run.code.resourcePool path) ≤
        classicalOperationBoundAtCount N count := by
    cases count with
    | zero =>
        have none := NativeRetryEmpty.code_pool (caller N) N path
        change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
          ((NativeRetryEmpty.code (caller N) N).resourcePool path) ≤ _
        rw [none]
        exact Nat.zero_le _
    | succ earlier =>
        exact run_supported_classicalOperations_le (caller N) nonQuantum N modulus environment
          (by omega : 0 < arithmeticBits N) specification (earlier + 1) input.state path supported
  exact ⟨spaces.1 _, gates .toffoli, gates .cnot, gates .singleQubit,
    time, ⟨spaces.1 _, spaces.2 _⟩, classical⟩

/-- Calibrated specialization of the same physical seven-coordinate observation. -/
public abbrev SupportedSevenCoordinateBounds [Configuration] (N : Nat) (η : Real) :=
  SevenCoordinateBoundsOn (algorithm N η).run.code
    (supportedCoordinateLimitsAtCount N (NativeFiniteRetry.Calibration.retryCount η))

/-- Original real calibration uses the same finite-count resource observation. -/
public lemma algorithm_supportedSevenCoordinates [Configuration] {N : Nat}
    (specification : Input N) (largeWidth : 5 ≤ Nat.clog 2 (N + 1)) (odd : Odd N) (η : Real)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment)
    {Reference : Register}
    (input : OracleInput .empty (caller N) Reference) (admitted : admitsModulus N input)
    (path : (algorithm N η).run.code.Path)
    (supported : (algorithm N η).run.Supports environment Reference input.state path) :
    SupportedSevenCoordinateBounds N η path :=
  algorithmAtCount_supportedSevenCoordinates specification largeWidth odd _ environment input
    (fun _ => admitted) path supported

/-- Extend a classical caller by the one actual borrowed modulus word. -/
public def callerWithBase (base : RuntimeCtx .quantum) (N : Nat) : RuntimeCtx .quantum :=
  borrowedContext base N

/-- Adding the borrowed classical word preserves the absence of caller quantum systems. -/
public lemma callerWithBase_noQuantum (base : RuntimeCtx .quantum) (quiet : base.quantumWires = [])
    (N : Nat) : (callerWithBase base N).quantumWires = [] :=
  borrowedContext_empty base quiet N

/-- The stored program also runs above any existing caller with no quantum wires. -/
public def algorithmWithCallerAtCount [Configuration] (base : RuntimeCtx .quantum)
    (quiet : base.quantumWires = []) (N count : Nat) :
    Algorithm (.quantum AlgorithmGate.model .empty BitWord.model .empty) (callerWithBase base N)
      (outputContext (callerWithBase base N) (callerWithBase_noQuantum base quiet N) N count)
      (LatticeBatchRecoveryOutput.OutputShape N) :=
  storedAlgorithm base quiet N count

/-- Independent full-domain bounds for an actual caller. Only the native sampling members
and the once-prepared bank contribute gate counts and quantum duration. -/
public def coordinateLimitsForCaller [Configuration] (ctx : RuntimeCtx .quantum) (N count : Nat) :
    CoordinateLimits where
  qubits := (ctx.residentSpace + runtimeSpaceLimit N count) (.quantumSystems 2)
  toffoli := if count = 0 then 0 else positiveAllPathGateBound N count .toffoli
  cnot := if count = 0 then 0 else positiveAllPathGateBound N count .cnot
  singleQubit := if count = 0 then 0 else positiveAllPathGateBound N count .singleQubit
  quantumTime := if count = 0 then 0 else 1 + count * membersQuantumTimeBound N
  residentClassicalBits := (ctx.residentSpace + runtimeSpaceLimit N count) .classicalBits
  auxiliaryClassicalBits := (ctx.auxiliarySpace + runtimeSpaceLimit N count) .classicalBits
  classicalOperations := runEventCountBound N count

/-- The canonical caller's full-domain resource ceilings on all paths of any finite count. -/
public abbrev coordinateLimitsAtCount [Configuration] (N count : Nat) : CoordinateLimits :=
  coordinateLimitsForCaller (caller N) N count

/-- The problem's native gate allowance fits the full-domain path ceiling. -/
public lemma problem_gateCount_le_coordinateLimits (N additionalMembers : Nat)
    (members : 14 ≤ additionalMembers) (η : Real) (positive : 0 < η) (small : η < 1)
    (coordinate : AlgorithmGate.Coordinate) :
    letI : Configuration := ⟨additionalMembers, members⟩
    let limits := coordinateLimitsAtCount N (NativeFiniteRetry.Calibration.retryCount η)
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
      (.gate coordinate) (problem N additionalMembers members η positive small).resources.events ≤
      match coordinate with
      | .toffoli => limits.toffoli
      | .cnot => limits.cnot
      | .singleQubit => limits.singleQubit := by
  let configuration : Configuration := ⟨additionalMembers, members⟩
  let count := NativeFiniteRetry.Calibration.retryCount η
  let event : Resource.Event Model := .gate coordinate
  have events : (problem N additionalMembers members η positive small).resources.events =
      literalRunEvents N additionalMembers count := rfl
  have ceiling : (match coordinate with
      | .toffoli => (coordinateLimitsAtCount N count).toffoli
      | .cnot => (coordinateLimitsAtCount N count).cnot
      | .singleQubit => (coordinateLimitsAtCount N count).singleQubit) =
      if count = 0 then 0 else positiveAllPathGateBound N count coordinate := by
    cases coordinate <;> rfl
  change ResourcePool.count event _ ≤ _
  rw [events, ceiling]
  by_cases empty : count = 0
  · simp [literalRunEvents, empty]
  have separate : literalRunEvents N additionalMembers count =
      literalRunClassical N additionalMembers count + positiveQuantumBudget N count := by
    rw [RSA2048.Measured.Runtime.positiveQuantumBudget_eq_literal]
    simp only [literalRunEvents, empty, ↓reduceIte]
    rfl
  rw [separate, ResourcePool.count_add, literal_paid_gate_count, Nat.zero_add]
  simpa only [empty, ↓reduceIte] using
    positiveQuantumBudget_gateCount_le_allPath N count coordinate

/-- Seven coordinates on the same finite-count algorithm at independently specified limits. -/
public abbrev SevenCoordinateBoundsAtCount [Configuration] (N count : Nat)
    (limits : CoordinateLimits) :=
  SevenCoordinateBoundsOn (algorithmAtCount N count).run.code limits

/-- All syntax paths satisfy the width-only bounds, including arbitrary classical caller space. -/
public lemma algorithmWithCallerAtCount_sevenCoordinates [Configuration]
    (base : RuntimeCtx .quantum) (quiet : base.quantumWires = []) {N : Nat}
    (specification : Input N) (count : Nat)
    (path : (algorithmWithCallerAtCount base quiet N count).run.code.Path) :
    SevenCoordinateBoundsOn (algorithmWithCallerAtCount base quiet N count).run.code
      (coordinateLimitsForCaller (callerWithBase base N) N count) path := by
  let ctx := callerWithBase base N
  let noWires := borrowedContext_empty base quiet N
  let modulus := borrowedModulus base N
  let code := (algorithmWithCallerAtCount base quiet N count).run.code
  have spaces := run_space ctx noWires N modulus specification count path
  have gates (gate : AlgorithmGate.Coordinate) :
      ResourcePool.count (.gate gate : Resource.Event Model) (code.resourcePool path) ≤
        (if count = 0 then 0 else positiveAllPathGateBound N count gate) := by
    cases count with
    | zero =>
        change ResourcePool.count (.gate gate : Resource.Event Model)
          ((NativeRetryEmpty.code ctx N).resourcePool path) ≤ 0
        rw [NativeRetryEmpty.code_pool ctx N path]
        exact Nat.le_refl 0
    | succ earlier =>
        exact positive_allPath_gateCount_le ctx noWires N modulus specification earlier gate path
  have time : code.quantumTime path ≤ (coordinateLimitsForCaller ctx N count).quantumTime := by
    cases count with
    | zero => exact Nat.le_refl 0
    | succ earlier =>
        exact positive_allPath_samplingTime_le ctx noWires N modulus specification earlier path
  exact ⟨spaces.1 _, gates .toffoli, gates .cnot, gates .singleQubit, time,
    ⟨spaces.1 _, spaces.2 _⟩,
    run_classicalOperations_le ctx noWires N modulus specification count path⟩

/-- Every path of every nontrivial modulus satisfies the full-domain seven-coordinate bounds. -/
public lemma algorithmAtCount_sevenCoordinates [Configuration] {N : Nat}
    (specification : Input N) (count : Nat) (path : (algorithmAtCount N count).run.code.Path) :
    SevenCoordinateBoundsAtCount N count (coordinateLimitsAtCount N count) path :=
  algorithmWithCallerAtCount_sevenCoordinates .empty rfl specification count path

/-- Every path at the calibrated retry count is observed on the same public algorithm. -/
public abbrev SevenCoordinateBounds [Configuration] (N : Nat) (η : Real) :=
  SevenCoordinateBoundsOn (algorithm N η).run.code
    (coordinateLimitsAtCount N (NativeFiniteRetry.Calibration.retryCount η))

/-- The original real failure target specializes the unrestricted finite-count bounds. -/
public lemma algorithm_sevenCoordinates [Configuration] {N : Nat} (specification : Input N)
    (η : Real) (path : (algorithm N η).run.code.Path) : SevenCoordinateBounds N η path :=
  algorithmAtCount_sevenCoordinates specification _ path

end

end QuantumAlg.Factoring.RSA
