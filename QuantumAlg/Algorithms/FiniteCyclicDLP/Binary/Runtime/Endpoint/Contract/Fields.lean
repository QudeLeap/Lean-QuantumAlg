/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.NativePaths
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Success.Canonical
import all QuantumAlg.Core.Algorithm.AlgorithmRun.Prefix
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-! # The original acceptance and resource observations of the actual runtime program -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution
open Geometry (ofProblem ofProblem_fits)

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]
variable (source : KnownOrderProblem G)

private abbrev endpointRun (source : KnownOrderProblem G) :
    AlgorithmRun (Geometry.model (ofProblem source) G)
      (inputContext (ofProblem source) G) (resultContext (ofProblem source) G)
      (.option (.unsignedWord (ofProblem source).phaseWidth)) :=
  @run (ofProblem source) G _ _ (ofProblem_fits source)

attribute [local irreducible] AlgorithmRun.executionDistribution AlgorithmRun.outputDistribution
  AlgorithmRun.relationalDistribution Circuit.pathFintype

private lemma mapped_singleton_eq_relational {A B : Type} (distribution : PMF (A × B))
    (answer : B) :
    (distribution.map Prod.snd) answer = distribution.toOuterMeasure {pair | pair.2 = answer} := by
  have projected :
      (distribution.map Prod.snd).toOuterMeasure {answer} =
        distribution.toOuterMeasure (Prod.snd ⁻¹' ({answer} : Set B)) :=
    PMF.toOuterMeasure_map_apply Prod.snd distribution {answer}
  exact ((distribution.map Prod.snd).toOuterMeasure_apply_singleton answer).symm.trans
    (by simpa only [Set.preimage, Set.mem_singleton_iff] using projected)

/-- The original accepted residue has probability at least two thirds
on the same stored-input run. -/
private def original_relational_success (secret : Input source) {Reference : Register}
    (input : OracleInput ((ofProblem source).model G).classicalOracles
      (inputContext (ofProblem source) G) Reference)
    (admitted : InputAdmitted (ofProblem source) source (proofEnvironment source)
      input.caller.localState) :=
  let answer : CShape.Value (.option (.unsignedWord (ofProblem source).phaseWidth)) :=
    .optionSome (CShape.wordOfNat (OrderPreparation.width source) secret.secret.val)
  let output : ENNReal.ofReal ((2 : ℝ) / 3) ≤
      (endpointRun source).outputDistribution (proofEnvironment source) input answer :=
    @run_success G _ _ source secret (ofProblem_fits source) Reference input admitted
  let same := AlgorithmRun.relationalDistribution_map_output (endpointRun source)
    (proofEnvironment source) input
  let atom := congrArg (fun distribution : PMF _ => distribution answer) same
  let relation := mapped_singleton_eq_relational
    ((endpointRun source).relationalDistribution (proofEnvironment source) input) answer
  PLift.up (output.trans_eq (atom.symm.trans relation))

private lemma source_supported_record {Reference : Register}
    (input : OracleInput ((ofProblem source).model G).classicalOracles
      (inputContext (ofProblem source) G) Reference)
    (path : (endpointRun source).code.Path)
    (supported : (endpointRun source).Supports (proofEnvironment source)
      Reference input.state path) :
    ∃ returned : (endpointRun source).Record, returned.2.2.2 = path ∧
      0 < (((endpointRun source).execute (proofEnvironment source) Reference
        input.state).block returned).mass := by
  classical
  let actual := endpointRun source
  let projection (row : actual.Record) : actual.code.Path := row.2.2.2
  let output : ExecutionState actual.Record
      ((resultContext (ofProblem source) G).register.prod Reference) :=
    actual.execute (proofEnvironment source) Reference input.state
  have positive : 0 < ((output.mapClassical projection).block path).mass := supported
  have witnessed := @ExecutionState.mapClassical_block_mass_pos_iff actual.Record
    actual.code.Path _ _ _ ((resultContext (ofProblem source) G).register.prod Reference)
    output projection path
  exact witnessed.mp positive

private def NativePathLimits (path : (endpointRun source).code.Path) : Prop :=
  let nativeModel := (ofProblem source).model G
  let code := (endpointRun source).code
  let pool := code.resourcePool path
  let limits := BinaryEndpoint.publicCoordinates source
  ResourcePool.count (.oracle (model := nativeModel) .ux) pool ≤ limits.uxQueries ∧
  ResourcePool.count (.gate (model := nativeModel) .cnot) pool ≤ limits.cnotGates ∧
  ResourcePool.count (.gate (model := nativeModel) .singleQubit) pool ≤ limits.singleQubitGates ∧
  ResourcePool.count (.classicalQuery (model := nativeModel) .groupOperation) pool ≤
    limits.groupOperations ∧
  code.quantumTime path ≤ BinaryEndpoint.quantumTimeLimit source

private def ServicePathLimit (coordinate : ClassicalFiniteGroupOracle.Coordinate)
    (path : (endpointRun source).code.Path) : Prop :=
  ResourcePool.count (.classicalQuery (model := (ofProblem source).model G) coordinate)
    ((endpointRun source).code.resourcePool path) ≤
      BinaryEndpoint.sampleCount source *
        groupServiceCallsPerAttempt (ofProblem source).phaseWidth coordinate

private lemma supported_path_limits {Reference : Register}
    (input : OracleInput ((ofProblem source).model G).classicalOracles
      (inputContext (ofProblem source) G) Reference)
    (admitted : InputAdmitted (ofProblem source) source (proofEnvironment source)
      input.caller.localState)
    (path : (endpointRun source).code.Path)
    (supported : (endpointRun source).Supports (proofEnvironment source)
      Reference input.state path) :
    NativePathLimits source path ∧ ∀ coordinate, ServicePathLimit source coordinate path := by
  obtain ⟨returned, projection, positive⟩ := @source_supported_record G _ _ source
    Reference input path supported
  clear supported
  subst path
  have limits := @run_original_native_bounds G _ _ source (ofProblem_fits source)
    Reference input admitted returned positive
  refine ⟨limits.2, ?_⟩
  have paid : executedCount source ≤ BinaryEndpoint.sampleCount source :=
    limits.1.symm.trans_le limits.2.1
  have observed := @run_exactNative_paths G _ _ source (ofProblem_fits source)
    Reference input admitted returned positive
  intro coordinate
  have limit := Nat.mul_le_mul_right
    (groupServiceCallsPerAttempt (ofProblem source).phaseWidth coordinate) paid
  exact (observed.group coordinate).trans limit

/-- The actual supported paths respect the original source's quantum and group operation caps. -/
private lemma original_supported_native_bounds {Reference : Register}
    (input : OracleInput ((ofProblem source).model G).classicalOracles
      (inputContext (ofProblem source) G) Reference)
    (admitted : InputAdmitted (ofProblem source) source (proofEnvironment source)
      input.caller.localState)
    (path : (endpointRun source).code.Path)
    (supported : (endpointRun source).Supports (proofEnvironment source)
      Reference input.state path) :
    NativePathLimits source path :=
  (supported_path_limits source input admitted path supported).1

/-- Resets and equality tests retain their original one-per-check budget. -/
private lemma original_supported_service_bound {Reference : Register}
    (input : OracleInput ((ofProblem source).model G).classicalOracles
      (inputContext (ofProblem source) G) Reference)
    (admitted : InputAdmitted (ofProblem source) source (proofEnvironment source)
      input.caller.localState)
    (path : (endpointRun source).code.Path)
    (supported : (endpointRun source).Supports (proofEnvironment source)
      Reference input.state path)
    (coordinate : ClassicalFiniteGroupOracle.Coordinate) :
    ServicePathLimit source coordinate path :=
  (supported_path_limits source input admitted path supported).2 coordinate

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
