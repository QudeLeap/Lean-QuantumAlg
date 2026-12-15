/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.RSA2048
public import QuantumAlg.Algorithms.Factoring.RSA.Results
public import QuantumAlg.Algorithms.Factoring.RSA2048.Results.KeyGeneration
public import QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Algorithms.Factoring.RSA2048
import all QuantumAlg.Algorithms.Factoring.RSA.Results
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Borrowed.Run
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.ClassicalPool.Counts
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Endpoint
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Ledger
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Pool
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Space
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.ClassicalCount
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.Endpoint
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.GateBudget
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.OddTime
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.Peak
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.Peak.Bound

import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.EventCount
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.AllPath
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.AllPath.ClassicalLedger
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.AllPath.Toffoli
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Events
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Counts
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Resources

/-! # Original ordered key guarantee and actual four-batch RSA-2048 resources -/

namespace QuantumAlg.Factoring.RSA2048

open Execution EkeraHastadStyle.Canonical
open RSA.Measured.Runtime Measured.Runtime

noncomputable section

attribute [local instance] RSA.Configuration.rsa2048

/-- The exact same actual four batches used in the key average and the problem. -/
@[expose] public def algorithm (N : Nat) :
    Algorithm (.quantum AlgorithmGate.model .empty BitWord.model .empty) (RSA.caller N)
      (outputContext (RSA.caller N) (by rfl) N 4) (LatticeBatchRecoveryOutput.OutputShape N) :=
  RSA.algorithmAtCount N 4

/-- The same actual run satisfies the complete conditional specification. -/
public lemma algorithm_solves (N : Nat) : Algorithm.Solves (algorithm N) (problem N) :=
  solves_literal N

/-- Every syntactic path of the fixed candidate also satisfies the general four-batch bounds. -/
public lemma algorithm_allPathCoordinates {N : Nat} (specification : Input N)
    (path : (algorithm N).run.code.Path) :
    RSA.SevenCoordinateBoundsAtCount N 4 (RSA.coordinateLimitsAtCount N 4) path :=
  RSA.algorithmAtCount_sevenCoordinates specification 4 path

/-- Every original good key supplies a witness for the independent fixed problem. -/
public def factorWitness {N : Nat} (key : NativeRSA2048.FixedKeyModel N) :
    (problem N).Witness := key

/-- Every original fixed key supplies a valid specification for the borrowed-input problem. -/
public lemma source_valid {N : Nat} (key : NativeRSA2048.FixedKeyModel N)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment)
    {Reference : Register} (original : OracleInput .empty (RSA.caller N) Reference) :
    (problem N).valid environment (factorWitness key) original.caller.localState :=
  trivial

/-- The four-batch schedule requires the actual borrowed modulus on the caller. -/
public lemma source_initialized {N : Nat} (key : NativeRSA2048.FixedKeyModel N)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment)
    {Reference : Register} (original : OracleInput .empty (RSA.caller N) Reference)
    (admitted : RSA.admitsLocalModulus N original) :
    (problem N).initialization environment (factorWitness key) original.localState :=
  fun _ => admitted

/-- Scalar allowance of the legacy RSA-2048 calculator, before borrowed-input storage. -/
@[expose] public def additionalSpace : SpacePool .quantum
  | .classicalBits => 1_053_148_158_593
  | .quantumSystems dimension => if dimension = 2 then 4_100 else 0

/-- The conditional threshold in the original named problem remains ninety-nine percent. -/
public lemma problem_successLB_ge_99
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment)
    {N : Nat} (key : NativeRSA2048.FixedKeyModel N) :
    ENNReal.ofReal ((99 : Real) / 100) ≤ ((problem N).successLB environment
      (factorWitness key)).value :=
  le_rfl

/-- The fixed resident coordinate includes the actual borrowed 2,049-bit modulus. -/
public lemma problem_resident_classicalBits (N : Nat) :
    (problem N).resources.resident .classicalBits = 1_053_148_168_835 := by
  change SpacePool.ofCounts [(.classicalBits, 1_053_148_168_835), (.quantumSystems 2, 4_100)]
    .classicalBits = 1_053_148_168_835
  simp [SpacePool.ofCounts]

/-- Program-owned workspace excludes the borrowed input cell from its auxiliary charge. -/
public lemma problem_auxiliary_classicalBits (N : Nat) :
    (problem N).resources.auxiliary .classicalBits = 1_053_148_166_786 := by
  change SpacePool.ofCounts [(.classicalBits, 1_053_148_166_786), (.quantumSystems 2, 4_100)]
    .classicalBits = 1_053_148_166_786
  simp [SpacePool.ofCounts]

/-- The fixed numerical problem charges the original measured and recycled bank. -/
public lemma problem_resident_qubits (N : Nat) :
    (problem N).resources.resident (.quantumSystems 2) = 4_100 := by
  change SpacePool.ofCounts [(.classicalBits, 1_053_148_168_835), (.quantumSystems 2, 4_100)]
    (.quantumSystems 2) = 4_100
  simp [SpacePool.ofCounts]

/-- The auxiliary caller role uses the same single measured bank. -/
public lemma problem_auxiliary_qubits (N : Nat) :
    (problem N).resources.auxiliary (.quantumSystems 2) = 4_100 := by
  change SpacePool.ofCounts [(.classicalBits, 1_053_148_166_786), (.quantumSystems 2, 4_100)]
    (.quantumSystems 2) = 4_100
  simp [SpacePool.ofCounts]

/-- The independent original four-batch quantum clock. -/
public lemma problem_quantumTimeLimit (N : Nat) :
    (problem N).quantumTimeLimit ≤ 110_026_640_794_801 := le_rfl

/-- Fixed independent resources of the canonical borrowed caller and the whole run. -/
@[expose] public def coordinateLimits : RSA.CoordinateLimits where
  qubits := 4_100
  toffoli := 19_254_517_596_160
  cnot := 74_265_936_855_040
  singleQubit := 16_506_186_343_601
  quantumTime := 110_026_640_794_801
  residentClassicalBits := 1_053_148_168_835
  auxiliaryClassicalBits := 1_053_148_166_786
  classicalOperations := 13_881_801_469_207_772_607

/-- The retained bank, native gates, clock, space, and paid operations of one physical path. -/
public structure SevenCoordinateBoundsOn {pre post : RuntimeCtx .quantum}
    (code : Circuit (.quantum AlgorithmGate.model .empty BitWord.model .empty) pre post true)
    (path : code.Path) : Prop where
  /-- Simultaneous resident qubits. -/
  qubits :
    code.peakResidentSpace path (.quantumSystems 2) ≤ coordinateLimits.qubits
  /-- All native Toffoli events. -/
  toffoli : ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
    (.gate AlgorithmGate.Coordinate.toffoli) (code.resourcePool path) ≤ coordinateLimits.toffoli
  /-- All native controlled-X events. -/
  cnot : ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
    (.gate AlgorithmGate.Coordinate.cnot) (code.resourcePool path) ≤ coordinateLimits.cnot
  /-- All native single-qubit events. -/
  singleQubit :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
      (.gate AlgorithmGate.Coordinate.singleQubit) (code.resourcePool path) ≤
        coordinateLimits.singleQubit
  /-- Complete quantum computation time. -/
  quantumTime : code.quantumTime path ≤ coordinateLimits.quantumTime
  /-- Classical storage counts both the original borrowed word and program-owned cells. -/
  resident :
    code.peakResidentSpace path .classicalBits ≤
      coordinateLimits.residentClassicalBits
  /-- Auxiliary classical cells are counted independently. -/
  auxiliary :
    code.peakAuxiliarySpace path .classicalBits ≤
      coordinateLimits.auxiliaryClassicalBits
  /-- Every actual classical instruction contributes its native unit count. -/
  classicalOperations :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (code.resourcePool path) ≤ coordinateLimits.classicalOperations

/-- The fixed public observation uses the same actual four-batch code. -/
public abbrev SevenCoordinateBounds {N : Nat} :=
  SevenCoordinateBoundsOn (algorithm N).run.code

private lemma exact_configuration_counts {N : Nat} (fixed : NativeRSA2048.FixedWidthModel N) :
    5 ≤ arithmeticBits N ∧ Odd N := by
  constructor
  · rw [NativeRSA2048.model_arithmeticBits_eq fixed]
    decide
  · rw [fixed.modulus_eq]
    exact RSA.Measured.measuredRSA_orderedKey_odd fixed.pair

private lemma as_source_specification {N : Nat} (fixed : NativeRSA2048.FixedWidthModel N) :
    Input N := by
  rw [fixed.modulus_eq]
  exact inputOfKeyPair fixed.pair

private abbrev RuntimeModel := RSA.Measured.Runtime.Model

private lemma namedGateCount_le (event : AlgorithmGate.Coordinate) :
    ResourcePool.count (.gate event : Resource.Event RuntimeModel) quantumLedger ≤
      match event with
      | .toffoli => coordinateLimits.toffoli
      | .cnot => coordinateLimits.cnot
      | .singleQubit => coordinateLimits.singleQubit := by
  cases event <;> norm_num [quantumLedger, fixedCoordinates, namedCoordinates, toffoliEvent,
    cnotEvent, singleQubitEvent, preparationEvent, measurementEvent, ResourcePool.ofCounts,
    ResourcePool.count_add, ResourcePool.count_singleton, coordinateLimits]

/-- Every stored four-batch path stays within the exact independent physical space limits. -/
public lemma algorithm_space_allPaths {N : Nat} (fixed : NativeRSA2048.FixedWidthModel N)
    (path : (algorithm N).run.code.Path) :
    (algorithm N).run.code.peakResidentSpace path (.quantumSystems 2) ≤ coordinateLimits.qubits ∧
    (algorithm N).run.code.peakResidentSpace path .classicalBits ≤
      coordinateLimits.residentClassicalBits ∧
    (algorithm N).run.code.peakAuxiliarySpace path .classicalBits ≤
      coordinateLimits.auxiliaryClassicalBits := by
  let base : RuntimeCtx .quantum := .empty
  let caller := borrowedContext base N
  let empty := borrowedContext_empty base rfl N
  let modulus := borrowedModulus base N
  have spaces := run_space caller empty N modulus (as_source_specification fixed) 4 path
  have resident := canonical_resident_eq_literal fixed
  have auxiliary := canonical_auxiliary_eq_literal fixed
  exact ⟨(spaces.1 (.quantumSystems 2)).trans_eq
    (by rw [resident]; simp [SpacePool.ofCounts, coordinateLimits]),
    (spaces.1 .classicalBits).trans_eq (by rw [resident]; rfl),
    (spaces.2 .classicalBits).trans_eq (by rw [auxiliary]; rfl)⟩

/-- One actual admitted path satisfies the native limits and the recalculated paid storage. -/
public lemma algorithm_sevenCoordinates {N : Nat} (fixed : NativeRSA2048.FixedWidthModel N)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment)
    {Reference : Register} (input : OracleInput .empty (RSA.caller N) Reference)
    (admitted : RSA.admitsModulus N input) (path : (algorithm N).run.code.Path)
    (supported : (algorithm N).run.Supports environment Reference input.state path) :
    SevenCoordinateBounds path := by
  let base : RuntimeCtx .quantum := .empty
  let caller := borrowedContext base N
  let empty := borrowedContext_empty base rfl N
  let modulus := borrowedModulus base N
  let raw := as_source_specification fixed
  have widths := exact_configuration_counts fixed
  let code : Circuit RuntimeModel _ _ true := (algorithm N).run.code
  have quantumBound : quantumPool code path ≤ positiveQuantumBudget N 4 :=
    positive_supported_odd_pool_le caller empty N modulus raw environment
      widths.1 widths.2 3 input.state admitted path supported
  rw [positiveQuantumBudget_eq_ledger fixed] at quantumBound
  have spaces := algorithm_space_allPaths fixed path
  have nativeTime := runtime_supported_oddTime_le caller empty fixed raw modulus
    environment input.state admitted path supported
  have actualClassical := run_supported_classicalOperations_le caller empty N modulus environment
    (by omega : 0 < arithmeticBits N) raw 4 input.state path supported
  have gate (event : AlgorithmGate.Coordinate) :
      ResourcePool.count (.gate event : Resource.Event RuntimeModel) (code.resourcePool path) ≤
        ResourcePool.count (.gate event : Resource.Event RuntimeModel) quantumLedger :=
    (gateCount_projected event code path).symm.trans_le
      (ResourcePool.le_iff_count.mp quantumBound (.gate event))
  refine ⟨?_, ?_, ?_, ?_, nativeTime, ?_, ?_, actualClassical.trans
    (runClassicalBudget_card_le fixed)⟩
  · exact spaces.1
  · exact (gate .toffoli).trans (namedGateCount_le .toffoli)
  · exact (gate .cnot).trans (namedGateCount_le .cnot)
  · exact (gate .singleQubit).trans (namedGateCount_le .singleQubit)
  · exact spaces.2.1
  · exact spaces.2.2

/-- Independent fixed gate count for each native gate coordinate. -/
@[expose] public def gateCountBound : AlgorithmGate.Coordinate → Nat
  | .toffoli => 19_254_517_596_160
  | .cnot => 74_265_936_855_040
  | .singleQubit => 16_506_186_343_601

/-- Independent event cardinality charges the entire four-batch native envelope. -/
public def eventCountBound (N : Nat) : Nat :=
  (runEventBudget N 4).card

private lemma eventCount_of_pool_le {pre post : RuntimeCtx .quantum}
    (code : Circuit RuntimeModel pre post true) (path : code.Path)
    (bound : ResourcePool RuntimeModel) (counts : code.resourcePool path ≤ bound) :
    (code.eventTrace path).length ≤ bound.card :=
  Multiset.card_le_card counts

/-- The fixed independent problem projects the original native gate ceilings. -/
public lemma problem_gateCountLimit {N : Nat} (_fixed : NativeRSA2048.FixedWidthModel N)
    (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
      (.gate coordinate) (problem N).resources.events ≤ gateCountBound coordinate := by
  change ResourcePool.count (.gate coordinate : Resource.Event RuntimeModel)
    (literalRunClassical N 18 4 + quantumLedger) ≤ _
  rw [ResourcePool.count_add, literal_paid_gate_count, Nat.zero_add]
  have bound := namedGateCount_le coordinate
  cases coordinate <;> exact bound

private lemma namedMeasurementCount_le :
    ResourcePool.count (model := RuntimeModel) (.measurement (2 : ℕ+)) quantumLedger ≤
      2_750_117_806_640 := by
  norm_num [quantumLedger, fixedCoordinates, namedCoordinates, toffoliEvent, cnotEvent,
    singleQubitEvent, preparationEvent, measurementEvent, ResourcePool.ofCounts,
    ResourcePool.count_add, ResourcePool.count_singleton]

section

variable {N : Nat} (fixed : NativeRSA2048.FixedWidthModel N)
  (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment)
  {Reference : Register} (input : OracleInput .empty (RSA.caller N) Reference)
  (admitted : RSA.admitsModulus N input) (path : (algorithm N).run.code.Path)
  (supported : (algorithm N).run.Supports environment Reference input.state path)

include fixed admitted supported

private lemma supported_pool_le :
    (algorithm N).run.code.resourcePool path ≤ runEventBudget N 4 := by
  have widths := exact_configuration_counts fixed
  exact run_supported_eventPool_le (RSA.caller N) (by rfl) N (borrowedModulus .empty N)
    environment (as_source_specification fixed) 4 widths.1 widths.2 input.state admitted
    path supported

/-- Total native event count is bounded on this same supported path. -/
public lemma algorithm_eventCount_le :
    ((algorithm N).run.code.eventTrace path).length ≤ eventCountBound N := by
  let code : Circuit RuntimeModel _ _ true := (algorithm N).run.code
  let selected : code.Path := path
  exact eventCount_of_pool_le code selected (runEventBudget N 4)
    (supported_pool_le fixed environment input admitted path supported)

/-- The original native gate ceilings bound the counts on this same supported path. -/
public lemma algorithm_gateCount_le (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
      (.gate coordinate) ((algorithm N).run.code.resourcePool path) ≤
        gateCountBound coordinate := by
  have bounds := algorithm_sevenCoordinates fixed environment input admitted path supported
  cases coordinate
  · exact bounds.toffoli
  · exact bounds.cnot
  · exact bounds.singleQubit

/-- The measured events of the two banks and arithmetic remain separately bounded. -/
public lemma algorithm_measurementCount_le :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
      (.measurement (2 : ℕ+)) ((algorithm N).run.code.resourcePool path) ≤ 2_750_117_806_640 := by
  let code : Circuit RuntimeModel _ _ true := (algorithm N).run.code
  have widths := exact_configuration_counts fixed
  have quantumBound : quantumPool code path ≤ positiveQuantumBudget N 4 :=
    positive_supported_odd_pool_le (RSA.caller N) (by rfl) N (borrowedModulus .empty N)
      (as_source_specification fixed) environment widths.1 widths.2 3 input.state admitted
      path supported
  rw [positiveQuantumBudget_eq_ledger fixed] at quantumBound
  let event : Resource.Event RuntimeModel := .measurement (2 : ℕ+)
  have counted : ResourcePool.count event (quantumPool code path) ≤
      ResourcePool.count event quantumLedger :=
    ResourcePool.le_iff_count.mp quantumBound event
  have retained := quantumProjection_count code path (.measurement (2 : ℕ+)) rfl
  exact (retained.symm.trans_le counted).trans namedMeasurementCount_le

/-- The fixed quantum time includes initialization, both streams and arithmetic. -/
public lemma algorithm_quantumTime_le :
    (algorithm N).run.code.quantumTime path ≤ 110_026_640_794_801 :=
  (algorithm_sevenCoordinates fixed environment input admitted path supported).quantumTime

/-- The independently counted paid classical ledger bounds the supported actual execution. -/
public lemma algorithm_classicalOperation_le :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((algorithm N).run.code.resourcePool path) ≤ 13_881_801_469_207_772_607 :=
  (algorithm_sevenCoordinates fixed environment input admitted path supported).classicalOperations

end

/-- Complete role-specific resources on all supported paths of the legal input. -/
@[expose] public def ResourceBounds {N : Nat}
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment)
    {Reference : Register} (input : OracleInput .empty (RSA.caller N) Reference) : Prop :=
  ∀ path : (algorithm N).run.code.Path,
    (algorithm N).run.Supports environment Reference input.state path →
      (algorithm N).run.code.peakResidentSpace path ≤ (problem N).resources.resident ∧
      (algorithm N).run.code.peakAuxiliarySpace path ≤ (problem N).resources.auxiliary ∧
      (algorithm N).run.code.quantumTime path ≤ 110_026_640_794_801 ∧
      ((algorithm N).run.code.eventTrace path).length ≤ eventCountBound N ∧
      ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        ((algorithm N).run.code.resourcePool path) ≤ 13_881_801_469_207_772_607

/-- Every admitted exact-width key satisfies the complete supported-path resource contract. -/
public lemma algorithm_resourceBounds {N : Nat} (fixed : NativeRSA2048.FixedWidthModel N)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment)
    {Reference : Register} (input : OracleInput .empty (RSA.caller N) Reference)
    (admitted : RSA.admitsModulus N input) : ResourceBounds environment input := by
  intro path supported
  have spaces := run_space (RSA.caller N) (by rfl) N (borrowedModulus .empty N)
    (as_source_specification fixed) 4 path
  exact ⟨spaces.1.trans_eq (canonical_resident_eq_literal fixed),
    spaces.2.trans_eq (canonical_auxiliary_eq_literal fixed),
    algorithm_quantumTime_le fixed environment input admitted path supported,
    algorithm_eventCount_le fixed environment input admitted path supported,
    algorithm_classicalOperation_le fixed environment input admitted path supported⟩

/-- Both classical peaks fit, including the borrowed word, even on an unsupported path. -/
public lemma algorithm_classicalMemory_emptyBase_le_132GB {N : Nat}
    (fixed : NativeRSA2048.FixedWidthModel N) (path : (algorithm N).run.code.Path) :
    (algorithm N).run.code.peakResidentSpace path .classicalBits ≤ 132 * 8 * 10 ^ 9 ∧
      (algorithm N).run.code.peakAuxiliarySpace path .classicalBits ≤ 132 * 8 * 10 ^ 9 :=
  RSA2048.Measured.Runtime.classicalPeak_le_132GB fixed path

private lemma nativeCount_allPaths (base : RuntimeCtx .quantum)
    (quiet : base.quantumWires = []) {N : Nat} (fixed : NativeRSA2048.FixedWidthModel N)
    (path : (RSA.algorithmWithCallerAtCount base quiet N 4).run.code.Path)
    (gate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
      (.gate gate) ((RSA.algorithmWithCallerAtCount base quiet N 4).run.code.resourcePool path) ≤
        NativeBound.axis gate 19_280_944_914_480 74_289_339_850_800 16_528_139_313_201 := by
  have width : arithmeticBits N = 2048 := NativeRSA2048.model_arithmeticBits_eq fixed
  have wide : 2 ≤ arithmeticBits N := by rw [width]; decide
  have full := NativeBound.positive gate (RSA.callerWithBase base N)
    (borrowedContext_empty base quiet N) N (borrowedModulus base N)
    (as_source_specification fixed) wide 3 path
  refine full.trans ?_
  rw [NativeRSA2048.model_shortLogBits_eq fixed, NativeRSA2048.model_tradeoffBits_eq fixed,
    width]
  cases gate <;> decide

private lemma duration_eq_native (events : List (Resource.Event RuntimeModel)) :
    ResourcePool.weightedCount Resource.Event.quantumDuration (ResourcePool.ofList events) =
      ResourcePool.count (model := RuntimeModel) (.gate .toffoli) (ResourcePool.ofList events) +
      ResourcePool.count (model := RuntimeModel) (.gate .cnot) (ResourcePool.ofList events) +
      ResourcePool.count (model := RuntimeModel) (.gate .singleQubit)
        (ResourcePool.ofList events) := by
  simp only [ResourcePool.weightedCount_ofList, ResourcePool.count_ofList]
  induction events with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | classicalQuery impossible => exact nomatch impossible
    | oracle impossible => exact nomatch impossible
    | gate coordinate =>
      cases coordinate <;> simp [Resource.Event.quantumDuration, ih] <;> omega
    | _ => simp [Resource.Event.quantumDuration, ih]

private lemma nativeTotals {pre post : RuntimeCtx .quantum}
    (code : Circuit RuntimeModel pre post true) (path : code.Path)
    (gates : ∀ gate : AlgorithmGate.Coordinate,
      ResourcePool.count (model := RuntimeModel) (.gate gate) (code.resourcePool path) ≤
        NativeBound.axis gate 19_280_944_914_480 74_289_339_850_800 16_528_139_313_201) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
        (.gate .toffoli) (code.resourcePool path) ≤ 19_300_000_000_000 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
        (.gate .cnot) (code.resourcePool path) ≤ 74_300_000_000_000 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
        (.gate .singleQubit) (code.resourcePool path) ≤ 16_600_000_000_000 ∧
      code.quantumTime path ≤ 111_000_000_000_000 := by
  have t := gates .toffoli
  have c := gates .cnot
  have s := gates .singleQubit
  refine ⟨t.trans (by decide), c.trans (by decide), s.trans (by decide), ?_⟩
  exact (Circuit.depth_le_weightedCount_of_pool_le code Resource.Event.quantumDuration
    (code.resourcePool path) path le_rfl).trans
    ((duration_eq_native (code.eventTrace path)).trans_le
      ((Nat.add_le_add (Nat.add_le_add t c) s).trans (by decide)))

/-- Each native gate bound and the clock bound hold on this same syntactic path.
The stored seed X is charged once and a classical caller supplies no quantum wires. -/
public lemma algorithmWithCaller_nativeCosts_allPaths_rounded
    (base : RuntimeCtx .quantum) (quiet : base.quantumWires = []) {N : Nat}
    (fixed : NativeRSA2048.FixedWidthModel N)
    (path : (RSA.algorithmWithCallerAtCount base quiet N 4).run.code.Path) :
    let code := (RSA.algorithmWithCallerAtCount base quiet N 4).run.code
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
        (.gate .toffoli) (code.resourcePool path) ≤ 19_300_000_000_000 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
        (.gate .cnot) (code.resourcePool path) ≤ 74_300_000_000_000 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
        (.gate .singleQubit) (code.resourcePool path) ≤ 16_600_000_000_000 ∧
      code.quantumTime path ≤ 111_000_000_000_000 :=
  nativeTotals (RSA.algorithmWithCallerAtCount base quiet N 4).run.code path
    (nativeCount_allPaths base quiet fixed path)

/-- Every raw path of the stored-modulus program above a classical caller satisfies the
rounded Toffoli ceiling. No relation between different branch choices is required. -/
public lemma algorithmWithCaller_toffoliCount_allPaths_rounded
    (base : RuntimeCtx .quantum) (quiet : base.quantumWires = []) {N : Nat}
    (fixed : NativeRSA2048.FixedWidthModel N)
    (path : (RSA.algorithmWithCallerAtCount base quiet N 4).run.code.Path) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
      (.gate AlgorithmGate.Coordinate.toffoli)
      ((RSA.algorithmWithCallerAtCount base quiet N 4).run.code.resourcePool path) ≤
        19_300_000_000_000 :=
  (nativeCount_allPaths base quiet fixed path .toffoli).trans (by decide)

/-- The same rounded Toffoli bound holds on every path of the canonical four-batch run. -/
public lemma algorithm_toffoliCount_allPaths_rounded {N : Nat}
    (fixed : NativeRSA2048.FixedWidthModel N) (path : (algorithm N).run.code.Path) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
      (.gate AlgorithmGate.Coordinate.toffoli)
      ((algorithm N).run.code.resourcePool path) ≤ 19_300_000_000_000 :=
  algorithmWithCaller_toffoliCount_allPaths_rounded .empty rfl fixed path

section RoundedClassical

open ClassicalRoutines ShortDLP.CompiledMAU.Recycling.Measured.Runtime

private lemma fixedStreamEventCount_le (bits remaining position : Nat)
    (bitsBound : bits ≤ 2048) (room : position + remaining ≤ bits) :
    Stream.sumBound (Stream.stageCountBound 2048 bits) remaining position ≤
      remaining * 1_000_000_000 := by
  induction remaining generalizing position with
  | zero => exact Nat.le_refl 0
  | succ remaining ih =>
      have first : Stream.stageCountBound 2048 bits position ≤ 1_000_000_000 := by
        have cut := Nat.sub_le bits (position + 1)
        norm_num [Stream.stageCountBound]
        omega
      have tail := ih (position + 1) (by omega)
      change Stream.stageCountBound 2048 bits position +
        Stream.sumBound (Stream.stageCountBound 2048 bits) remaining (position + 1) ≤
        (remaining + 1) * 1_000_000_000
      exact (Nat.add_le_add first tail).trans_eq
        ((Nat.add_comm _ _).trans (Nat.succ_mul remaining 1_000_000_000).symm)

private lemma addFixedRoundBounds (a b : Nat) (first : a ≤ 1538 * 1_000_000_000)
    (second : b ≤ 513 * 1_000_000_000) :
    a + (30 * 2048 + 74 + b) + 1 + (2 * (2 * 2048 + 4) + 3) ≤ 3_000_000_000_000 := by
  omega

private lemma fixedRoundEventCount_le {N : Nat} (fixed : NativeRSA2048.FixedWidthModel N) :
    roundEventCountBound N ≤ 3_000_000_000_000 := by
  rw [roundEventCountBound, Member.programEventCountBound,
    NativeRSA2048.model_shortLogBits_eq fixed, NativeRSA2048.model_tradeoffBits_eq fixed,
    NativeRSA2048.model_arithmeticBits_eq fixed]
  rw [show NativeRSA2048.modulusBits = 2048 from rfl]
  rw [show (513 : Nat) + 1025 = 1538 from rfl]
  have first := fixedStreamEventCount_le 1538 1538 0 (by decide) (by decide)
  have second := fixedStreamEventCount_le 513 513 0 (by decide) (by decide)
  exact addFixedRoundBounds (Stream.sumBound (Stream.stageCountBound 2048 1538) 1538 0)
    (Stream.sumBound (Stream.stageCountBound 2048 513) 513 0) first second

private lemma fourBatchEventCount_le_classicalLedger_add (N : Nat) :
    runEventCountBound N 4 ≤ (runClassicalBudget N 4).card + (2 * arithmeticBits N + 7) +
      80 * roundEventCountBound N := by
  rw [show (runClassicalBudget N 4).card = _ from runClassicalBudget_card_succ N 3]
  simp only [runEventCountBound, batchEvents, sourceEvents, setupEvents, recoverEvents,
    selectEvents, FirstAccepted.Direct.Optional.Allocation.eventEnvelope_card]
  have m : RSA.membersPerBatch = 20 := rfl
  rw [m]
  omega

/-- The rounded paid-classical ceiling holds on every stored fixed-width path. -/
public lemma algorithm_classicalOperations_allPaths_rounded {N : Nat}
    (fixed : NativeRSA2048.FixedWidthModel N)
    (path : (algorithm N).run.code.Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((algorithm N).run.code.resourcePool path) ≤ 13_900_000_000_000_000_000 := by
  have bounds := algorithm_allPathCoordinates (as_source_specification fixed) path
  have actual := bounds.classicalOperations
  change _ ≤ runEventCountBound N 4 at actual
  have ledger := fourBatchEventCount_le_classicalLedger_add N
  rw [NativeRSA2048.model_arithmeticBits_eq fixed] at ledger
  have paid := Measured.Runtime.runClassicalBudget_card_le fixed
  change _ ≤ 13_881_801_469_207_772_607 at paid
  rw [show NativeRSA2048.modulusBits = 2048 from rfl] at ledger
  have roundBound := fixedRoundEventCount_le fixed
  exact actual.trans (by omega)

end RoundedClassical

/-- The reviewed ceilings apply together on every path, including branch choices that no
    input could realize. The tighter ledger for admitted executions remains separate. -/
public lemma algorithm_sevenCoordinates_allPaths_rounded {N : Nat}
    (fixed : NativeRSA2048.FixedWidthModel N) (path : (algorithm N).run.code.Path) :
    RSA.SevenCoordinateBoundsAtCount N 4
      { qubits := 4_100
        toffoli := 19_300_000_000_000
        cnot := 74_300_000_000_000
        singleQubit := 16_600_000_000_000
        quantumTime := 111_000_000_000_000
        residentClassicalBits := 132 * 8 * 10 ^ 9
        auxiliaryClassicalBits := 132 * 8 * 10 ^ 9
        classicalOperations := 13_900_000_000_000_000_000 } path := by
  have native := nativeTotals (algorithm N).run.code path
    (nativeCount_allPaths .empty rfl fixed path)
  exact ⟨(algorithm_space_allPaths fixed path).1, native.1, native.2.1, native.2.2.1,
    native.2.2.2, algorithm_classicalMemory_emptyBase_le_132GB fixed path,
    algorithm_classicalOperations_allPaths_rounded fixed path⟩

end

end QuantumAlg.Factoring.RSA2048
