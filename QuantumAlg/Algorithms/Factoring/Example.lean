/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import QuantumAlg.Init
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Supported.Bounds
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Endpoint
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Probability
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput

/-!
# Canonical factor-15 example

The caller stores `15 = 3 * 5` in its borrowed modulus word. Its two
factors certify the accepted event. The code samples its own base and retains
the original measurement, recovery and feedback records.
-/

section

namespace QuantumAlg
namespace Factoring
namespace Example

noncomputable section

/-- Public modulus of the fixed factoring example. -/
def modulus : Nat := 15

/-- The public semiprime model `15 = 3 * 5`. -/
def semiprimeModel : NumberTheory.Factoring.SemiprimeFactorModel modulus := by
  change NumberTheory.Factoring.SemiprimeFactorModel (3 * 5)
  exact NumberTheory.Factoring.SemiprimeFactorModel.ofDistinctPrimes
    (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 5) (by decide)

/-- The original nontrivial-modulus premise follows from the semiprime model. -/
lemma canonicalInput : ShorStyle.Canonical.Input modulus :=
  ShorStyle.Canonical.Probability.Input.ofSemiprimeModel semiprimeModel

/-- The canonical modulus register has four bits at `N = 15`. -/
@[simp] lemma modulusBits_eq_four :
    ShorStyle.Canonical.modulusBits modulus = 4 := by
  norm_num [ShorStyle.Canonical.modulusBits, modulus]

/-- The canonical phase register has eight bits at `N = 15`. -/
@[simp] lemma phaseBits_eq_eight :
    ShorStyle.Canonical.phaseBits modulus = 8 := by
  norm_num [ShorStyle.Canonical.phaseBits,
    ShorStyle.Canonical.modulusBits, modulus]

/-- Fixed one-percent failure budget for the concrete endpoint. -/
def publishedFailureBudget : FailureBudget where
  failureNumerator := 1
  failureDenominator := 100

lemma publishedFailureBudget_wellFormed :
    publishedFailureBudget.WellFormed := by
  constructor <;> norm_num [publishedFailureBudget]

/-- Exact rational form of the fixed public success threshold. -/
lemma publishedThreshold_eq_ninetyNineHundredths :
    FailureBudget.successThreshold publishedFailureBudget =
      ENNReal.ofReal ((99 : Real) / 100) := by
  unfold FailureBudget.successThreshold FailureBudget.value
    publishedFailureBudget
  congr 1
  norm_num

open ShorStyle ShorStyle.Canonical.DeclaredSource.Runtime Execution
open ShorStyle.RealTarget.CapacityInput

local instance {α : Type} : DecidableEq α := Classical.decEq α

private def fifteenWitness : Witness 4 :=
  ⟨modulus, semiprimeModel, by decide, by decide⟩

private def fifteenStore : Store (pre 4) := ⟨(CShape.wordOfNat 5 15, ())⟩

private abbrev exampleReference : Register := (pre 4).register

private def fifteenDensity :
    DensityOperator (Register.prod (pre 4).register exampleReference) :=
  DensityOperator.ofPure (NormalizedVector.ket
    ((pre 4).quantumLayout.zeroLabel, (pre 4).quantumLayout.zeroLabel))

private abbrev model := CapacityQuery.model 4

private def fifteenLabel : Store (pre 4) × model.HiddenState := (fifteenStore, ())

private def fifteenState : State (pre 4) exampleReference model.HiddenState :=
  ExecutionState.ofValue fifteenLabel fifteenDensity

private def fifteenInput : OracleInput model.classicalOracles (pre 4) exampleReference := by
  refine ⟨fifteenState, ?_⟩
  change fifteenState.mass = 1
  exact (ExecutionState.ofValue_mass fifteenLabel fifteenDensity).trans
    (DensityOperator.ofPure_normalized _)

private lemma fifteen_valid :
    valid (sourceEnvironment fifteenWitness) fifteenWitness fifteenInput.caller.localState := by
  refine ⟨rfl, ?_⟩
  intro store positive
  rw [Input.localState_block_mass] at positive
  change 0 < ((fifteenInput.state.mapClassical Prod.fst).block store).mass at positive
  obtain ⟨item, observed, before⟩ := (ExecutionState.mapClassical_block_mass_pos_iff
    fifteenInput.state Prod.fst store).mp positive
  have selected : item = fifteenLabel := by
    by_contra different
    change 0 < ((ExecutionState.ofValue fifteenLabel fifteenDensity).block item).mass at before
    rw [ExecutionState.ofValue_block, ite_eq_right different, DensityOperator.zero_mass] at before
    exact (lt_irrefl _ before)
  rw [selected] at observed
  rw [← observed]
  decide

/-- Every stored path for the same published input obeys the common classical allowance. -/
lemma factor15_allPaths_resources
    (path : (Rational.algorithm 4 (by decide) publishedFailureBudget.value).run.code.Path) :
    Rational.CoordinateBoundsAtClassicalLimit modulus (by decide) publishedFailureBudget.value
      (Rational.repetitionCount 4 publishedFailureBudget.value *
        (56 * 4 ^ 2 + 222 * 4 + 316) + 2) path :=
  Rational.algorithm_allPaths_coordinates modulus (by decide) (by decide) _ path

/-- The initialized stored factor-15 caller retains its original sharp scalar bounds. -/
lemma factor15_supported_resources
    (path : (Rational.algorithm 4 (by decide) publishedFailureBudget.value).run.code.Path)
    (supported : (Rational.algorithm 4 (by decide) publishedFailureBudget.value).run.Supports
      (sourceEnvironment fifteenWitness) exampleReference fifteenInput.state path) :
    Rational.SevenCoordinateBounds modulus (by decide) publishedFailureBudget.value path :=
  Rational.algorithm_sevenCoordinates semiprimeModel (by decide) _
    (sourceEnvironment fifteenWitness) fifteenInput ⟨rfl, fifteen_valid⟩ path supported

/-- The published factor-15 caller receives the original certified success bound. -/
theorem main :
    ENNReal.ofReal ((99 : Real) / 100) ≤
      ((Rational.algorithm 4 (by decide) publishedFailureBudget.value).relationalDistribution
        (sourceEnvironment fifteenWitness) fifteenInput).toOuterMeasure
        {pair | CapacityLoop.AcceptedFactor fifteenWitness.factors pair.2} := by
  have actual : (Rational.algorithm 4 (by decide) publishedFailureBudget.value).Solves
      (ShorStyle.problem 4 publishedFailureBudget.value (by decide)
        (publishedFailureBudget.value_pos publishedFailureBudget_wellFormed)) :=
    ShorStyle.algorithm_solves 4 publishedFailureBudget.value (by decide)
      (publishedFailureBudget.value_pos publishedFailureBudget_wellFormed)
  have valid : ShorStyle.Rational.validInput (sourceEnvironment fifteenWitness) fifteenWitness
      fifteenInput.caller.localState := ⟨rfl, fifteen_valid⟩
  rw [← publishedThreshold_eq_ninetyNineHundredths]
  exact actual.success (sourceEnvironment fifteenWitness) fifteenWitness exampleReference
    fifteenInput valid trivial

end

end Example
end Factoring
end QuantumAlg

end
