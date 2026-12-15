/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Retry.Fixture.Input
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.NativePaths.Query

/-! # The exact same full run uses different supported query counts at orders six and seven -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution RetryController

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

private lemma normalized_positive_block {Entries : Type} [Fintype Entries] {R : Register}
    (state : ExecutionState Entries R) (normal : state.IsNormalized) :
    ∃ row, 0 < (state.block row).mass := by
  by_contra! empty
  have none : state.mass = 0 := Finset.sum_eq_zero (fun row _ =>
    le_antisymm (empty row) (state.block row).mass_nonneg)
  exact zero_ne_one (none.symm.trans normal)

private def QueryCountSupport {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {shape : CShape} (program : AlgorithmRun model pre post shape)
    (env : model.Environment) {Reference : Register}
    (input : OracleInput model.classicalOracles pre Reference)
    (event : Resource.Event model) (count : Nat) : Prop :=
  ∃ row, 0 < ((program.execute env Reference input.state).block row).mass ∧
    ResourcePool.count event (program.code.resourcePool row.2.2.2) = count

private lemma QueryCountSupport.of_all {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {shape : CShape} (program : AlgorithmRun model pre post shape)
    (env : model.Environment) {Reference : Register}
    (input : OracleInput model.classicalOracles pre Reference)
    (event : Resource.Event model) (count : Nat)
    (exactCount : SupportedPathCount program env input event count) :
    QueryCountSupport program env input event count := by
  let after := program.execute env Reference input.state
  obtain ⟨row, live⟩ := normalized_positive_block after (program.execute_normalized env input)
  exact ⟨row, live, exactCount row live⟩

universe u

private lemma source_run_querySupport {G : Type u} [Group G] [Fintype G]
    (source : KnownOrderProblem G)
    (fits : (Geometry.ofProblem source).orderWidth + 1 ≤ (Geometry.ofProblem source).phaseWidth)
    {Reference : Register}
    (input : OracleInput ((Geometry.ofProblem source).model G).classicalOracles
      (inputContext (Geometry.ofProblem source) G) Reference)
    (admitted : InputAdmitted (Geometry.ofProblem source) source (proofEnvironment source)
      input.caller.localState) :
    QueryCountSupport (run (Geometry.ofProblem source) G fits) (proofEnvironment source) input
      (.oracle .ux) (executedCount source) :=
  QueryCountSupport.of_all (run (Geometry.ofProblem source) G fits) (proofEnvironment source)
    input (.oracle .ux) (executedCount source) (source_run_exact_query source fits input admitted)

private lemma admitted_run_querySupport {G : Type u} [Group G] [Fintype G] {geometry : Geometry}
    (source : KnownOrderProblem G) (same : Geometry.ofProblem source = geometry)
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth) {Reference : Register}
    (input : OracleInput (geometry.model G).classicalOracles (inputContext geometry G) Reference)
    (admitted : InputAdmitted geometry source (sourceEnvironment geometry source same)
      input.caller.localState) :
    QueryCountSupport (run geometry G fits) (sourceEnvironment geometry source same) input
      (.oracle (model := geometry.model G) .ux) (executedCount source) := by
  subst geometry
  exact source_run_querySupport source fits input admitted

private lemma fixture_query_support (source : KnownOrderProblem TestGroup)
    (same : Geometry.ofProblem source = testGeometry) (small : source.order < 16) :
    QueryCountSupport fixtureRun (sourceEnvironment testGeometry source same)
      (fixtureOracleInput source) (.oracle (model := fixtureModel) .ux) (executedCount source) :=
  admitted_run_querySupport source same fixtureFits (fixtureOracleInput source)
    (exactFixture_admitted source same small)

/-- Two actual supported records of the same full program spend 6000 and 1469 calls. -/
lemma same_run_queries_six_seven :
    QueryCountSupport fixtureRun (sourceEnvironment testGeometry six geometry_six_seven.1)
      (fixtureOracleInput six) (.oracle (model := fixtureModel) .ux) 6000 ∧
    QueryCountSupport fixtureRun (sourceEnvironment testGeometry seven geometry_six_seven.2)
      (fixtureOracleInput seven) (.oracle (model := fixtureModel) .ux) 1469 := by
  have countSix : executedCount six = 6000 := by
    change cappedRetryCount 6 3 7 = 6000
    exact common_capacity_retry_counts.1
  have countSeven : executedCount seven = 1469 := by
    change cappedRetryCount 7 3 7 = 1469
    exact common_capacity_retry_counts.2
  exact ⟨countSix ▸ fixture_query_support six geometry_six_seven.1 (by decide),
    countSeven ▸ fixture_query_support seven geometry_six_seven.2 (by decide)⟩

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
