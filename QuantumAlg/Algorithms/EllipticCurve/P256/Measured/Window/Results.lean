/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.EllipticCurve.P256
public import QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Resources
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Context
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Circuit
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Run
import all QuantumAlg.Algorithms.EllipticCurve.P256
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Algorithm
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Work
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Success
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Resources
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Probability.Actual.Uniqueness
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Probability.Domain
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Recovery.Contract

/-!
# Complete original-input correctness and resources of the same actual window algorithm

The input instance occurs in the specification. All bounds and the success
floor apply to the same program, with its borrowed-state and reference guarantees.
-/

namespace QuantumAlg.EllipticCurve.P256

open Measured.Window

/-- Compatibility name for the contract in P256LogicalResources.problem.

**Input.**
- The same borrowed canonical P-256 record, with any external reference.
**Output.**
- The optional scalar must be below the subgroup order and solve the public equation.
**Resource budget.**
- P256LogicalResources.problem supplies all event, space, time and syntax limits.
**Success.**
- The same 99 percent threshold, joint restoration and zero-bank guarantees apply.
**Source.**
- See P256LogicalResources.problem for the specialization of [PZ03, ecc.tex:448-556].
-/
public noncomputable abbrev problem :
    Problem (.quantum AlgorithmGate.model .empty BitWord.model) Pre Post OutputShape :=
  P256LogicalResources.problem

end QuantumAlg.EllipticCurve.P256

namespace QuantumAlg.EllipticCurve.P256.Measured.Window

noncomputable section

/-- The actual paid algorithm meets the full original problem and all seven independent bounds. -/
public lemma completeContract :
    algorithm.Solves P256LogicalResources.problem ∧
      ∀ path : algorithm.run.code.Path, Resources.SevenCoordinateBounds path :=
  ⟨P256LogicalResources.candidate_solves, Resources.run_sevenCoordinates⟩

/-- All seven quantum ceilings hold jointly on every full path of the certified algorithm.
The first five cover qubit space, three native gate counts and quantum time in
`SevenCoordinateBounds`. The remaining two account for measurements and preparations. -/
public lemma completeQuantumContract :
    algorithm.Solves P256LogicalResources.problem ∧
      ∀ path : algorithm.run.code.Path, Resources.SevenCoordinateBounds path ∧
        ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model)
          (.measurement (2 : ℕ+)) (algorithm.run.code.resourcePool path) ≤ 215432 ∧
        ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model)
          (.preparation (2 : ℕ+)) (algorithm.run.code.resourcePool path) ≤ 854 :=
  ⟨completeContract.1, fun path => ⟨completeContract.2 path,
    Resources.run_measurement_le path, Resources.run_preparation_le path⟩⟩

open Execution

/-- One checked attempt uses the shared positive-round bank, cleanup and paid output pack. -/
public def oneRoundRun :
    AlgorithmRun (.quantum AlgorithmGate.model .empty BitWord.model) Pre Post OutputShape :=
  PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling.p256ScopedRetryRun
    endpointPre endpointEmpty .empty endpointInput 1

variable
  (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment)
  (instanceData : P256LogicalResources.problem.Witness) {Reference : Register}
  (input : OracleInput .empty Pre Reference)
  (valid : P256LogicalResources.problem.valid environment instanceData input.caller.localState)

private lemma one_round_distribution_eq :
    let run := PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling.p256ScopedRetryRun
      endpointPre endpointEmpty .empty endpointInput 1
    run.relationalDistribution environment input =
      oneRoundRun.relationalDistribution environment input :=
  rfl

include valid in
/-- A single checked attempt already solves the same input event with probability at least 4/5. -/
public lemma success_one_round :
    ENNReal.ofReal (4 / 5 : ℝ) ≤
      (oneRoundRun.relationalDistribution environment input).toOuterMeasure
        {pair | P256LogicalResources.problem.accepts environment instanceData pair.1 pair.2} :=
  let same := one_round_distribution_eq environment input
  let bound := endpoint_oneRound instanceData environment input valid
  bound.trans_eq (P256LogicalResources.accepted_run_mass_eq environment instanceData same)

include valid in
/-- The fixed program has the stronger three-attempt floor on every admitted input. -/
public lemma success_three_rounds :
    ENNReal.ofReal (124 / 125 : ℝ) ≤
      (algorithm.relationalDistribution environment input).toOuterMeasure
        {pair | P256LogicalResources.problem.accepts environment instanceData pair.1 pair.2} :=
  let same := P256LogicalResources.endpoint_distribution_eq environment input
  let bound := endpoint_threeRounds instanceData environment input valid
  bound.trans_eq (P256LogicalResources.accepted_run_mass_eq environment instanceData same)

/-- A scalar encoded in the same optional result type as the complete run. -/
public def scalarOutput (word : (CShape.unsignedWord 260).Value) : OutputShape.Value :=
  .optionSome word

private lemma checked_output_distribution_eq :
    let run := PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling.p256ScopedRetryRun
      endpointPre endpointEmpty .empty endpointInput 3
    algorithm.outputDistribution environment input = run.outputDistribution environment input :=
  rfl

include valid in
/-- A nonempty scalar that fails the public verification event has probability zero. -/
public lemma wrong_output_probability_zero
    (store : Store Pre) (word : (CShape.unsignedWord 260).Value)
    (wrong : ¬ P256LogicalResources.problem.accepts environment instanceData store
      (scalarOutput word)) :
    algorithm.outputDistribution environment input (scalarOutput word) = 0 := by
  let witness := p256InputWitness instanceData
  let secret := FiniteCyclicDLP.Canonical.Probability.SecretInput.ofKnownOrderProblem
    (PrimeFieldShortWeierstrass.ECDLP.Canonical.problem witness.instanceData)
  have different : word ≠ CShape.wordOfNat 260 secret.secret.val := by
    intro equal
    exact wrong ((Recovery.acceptedOutput_iff_secret instanceData secret
      (.optionSome word)).mpr (congrArg CShape.Value.optionSome equal))
  have verified := selected_wrong_probability_zero endpointPre endpointEmpty environment
    endpointInput input witness secret (endpoint_admitted instanceData input valid)
    (p256_input_large instanceData) 2 word different
  have same := checked_output_distribution_eq environment input
  let observe (dist : PMF OutputShape.Value) := dist (scalarOutput word)
  exact (congrArg observe same).trans verified

include valid in
/-- Every supported path on a canonical input pays for the test and uses the large-order arm. -/
public lemma Resources.run_supported_classicalOperations_le (path : algorithm.run.code.Path)
    (supported : algorithm.run.Supports environment Reference input.state path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (algorithm.run.code.resourcePool path) ≤ 11207059395 :=
  endpoint_supported_work instanceData environment input valid path supported

end

end QuantumAlg.EllipticCurve.P256.Measured.Window
