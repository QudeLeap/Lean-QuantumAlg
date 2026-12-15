/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Retry.Fixture.Input
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Success.Canonical

/-! # Actual output for both admitted inputs of the shared fixture program -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

private def runZeroMass (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (environment : (geometry.model G).Environment) {Reference : Register}
    (input : OracleInput (geometry.model G).classicalOracles (inputContext geometry G) Reference) :
    ENNReal :=
  (run geometry G fits).outputDistribution environment input
    (.optionSome (CShape.wordOfNat geometry.phaseWidth 0))

private lemma identity_answer_mass {G : Type u} [Group G] (source : KnownOrderProblem G)
    (unit : source.target = 1) {width : Nat}
    (law : PMF (CShape.Value (.option (.unsignedWord width))))
    (correct : ∀ witness : Input source, ENNReal.ofReal ((2 : ℝ) / 3) ≤
      law (.optionSome (CShape.wordOfNat width witness.secret.val))) :
    ENNReal.ofReal ((2 : ℝ) / 3) ≤ law (.optionSome (CShape.wordOfNat width 0)) := by
  let witness : Input source := ⟨0, by simp only [ZMod.val_zero, pow_zero, unit]⟩
  have value : witness.secret.val = 0 := ZMod.val_zero
  exact (correct witness).trans_eq
    (congrArg (fun value => law (.optionSome (CShape.wordOfNat width value))) value)

private lemma source_run_returns_zero {G : Type u} [Group G] [Fintype G]
    (source : KnownOrderProblem G) (unit : source.target = 1)
    (fits : (Geometry.ofProblem source).orderWidth + 1 ≤ (Geometry.ofProblem source).phaseWidth)
    {Reference : Register}
    (input : OracleInput ((Geometry.ofProblem source).model G).classicalOracles
      (inputContext (Geometry.ofProblem source) G) Reference)
    (admitted : InputAdmitted (Geometry.ofProblem source) source (proofEnvironment source)
      input.caller.localState) :
    ENNReal.ofReal ((2 : ℝ) / 3) ≤
      runZeroMass (Geometry.ofProblem source) G fits (proofEnvironment source) input :=
  identity_answer_mass source unit
    ((run (Geometry.ofProblem source) G fits).outputDistribution (proofEnvironment source) input)
    (fun witness => run_success source witness fits input admitted)

private lemma admitted_run_returns_zero {G : Type u} [Group G] [Fintype G] {geometry : Geometry}
    (source : KnownOrderProblem G) (same : Geometry.ofProblem source = geometry)
    (unit : source.target = 1) (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    {Reference : Register} (input : OracleInput (geometry.model G).classicalOracles
      (inputContext geometry G) Reference)
    (admitted : InputAdmitted geometry source (sourceEnvironment geometry source same)
      input.caller.localState) :
    ENNReal.ofReal ((2 : ℝ) / 3) ≤
      runZeroMass geometry G fits (sourceEnvironment geometry source same) input := by
  subst geometry
  exact source_run_returns_zero source unit fits input admitted

private lemma fixture_run_returns_zero (source : KnownOrderProblem TestGroup)
    (same : Geometry.ofProblem source = testGeometry) (unit : source.target = 1)
    (small : source.order < 16) :
    ENNReal.ofReal ((2 : ℝ) / 3) ≤ runZeroMass testGeometry TestGroup fixtureFits
      (sourceEnvironment testGeometry source same) (fixtureOracleInput source) :=
  admitted_run_returns_zero source same unit fixtureFits (fixtureOracleInput source)
    (exactFixture_admitted source same small)

/-- The same `(3,7)` code returns the correct exponent for each of its two borrowed stores. -/
lemma same_run_returns_zero_six_seven :
    ENNReal.ofReal ((2 : ℝ) / 3) ≤ runZeroMass testGeometry TestGroup fixtureFits
      (sourceEnvironment testGeometry six geometry_six_seven.1) (fixtureOracleInput six) ∧
    ENNReal.ofReal ((2 : ℝ) / 3) ≤ runZeroMass testGeometry TestGroup fixtureFits
      (sourceEnvironment testGeometry seven geometry_six_seven.2) (fixtureOracleInput seven) :=
  ⟨fixture_run_returns_zero six geometry_six_seven.1 rfl (by decide),
    fixture_run_returns_zero seven geometry_six_seven.2 rfl (by decide)⟩

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
