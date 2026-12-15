/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Phase
import all QuantumAlg.Util.Real.CapacityCalibration

/-!
# Exact one-attempt source floor at public capacity

The trimmed packed draw has the original distribution. The same selected
natural base enters the declared query at capacity phase width. The counted
good first proposal and its own recoverable Fourier outcome give the
original probability floor, which also bounds the public-capacity target.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery

open OrderFinding

noncomputable section

abbrev SourceOutcomeAt (N width : Nat) :=
  Fin (2 ^ residueSamplingBits N) × TerminalZMeasure.Outcome (2 * width)

private lemma width_fits {N width : Nat} (bounds : RegisterBounds N width) :
    modulusBits N ≤ width :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < (2 : Nat))).2 bounds.register_fits

/-- The original parameter's natural base fits the physically declared public width. -/
def sourceBase {N width : Nat} (input : Input N) (bounds : RegisterBounds N width)
    (sample : Fin (2 ^ residueSamplingBits N)) : Fin (2 ^ width) :=
  ⟨(parameterValue input sample).first.toNat,
    (parameterValue input sample).first.toNat_lt.trans_le (Nat.pow_le_pow_right
      (by decide : 0 < (2 : Nat)) (width_fits bounds))⟩

/-- The same proposal draw supplies the base of its own conditional capacity-width measurement. -/
def sourceDistribution {N width : Nat} (input : Input N) (bounds : RegisterBounds N width) :
    PMF (SourceOutcomeAt N width) :=
  (finiteUniformPMF (Fin (2 ^ residueSamplingBits N))).bind fun sample =>
    (DeclaredSource.outcomePMF bounds (2 * width) (sourceBase input bounds sample)).map
      (fun measurement => (sample, measurement))

/-- The original good-unit event at the actual capacity phase width. -/
def goodOutcome {N width : Nat} (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (outcome : SourceOutcomeAt N width) : Prop :=
  ∃ unit, unit ∈ declared.goodEventUnits ∧
    parameterValue (Probability.Input.ofSemiprimeModel declared) outcome.1 =
      Probability.unitParameter (Probability.Input.ofSemiprimeModel declared) unit ∧
    ShorSourceJoint.NativeRecoverableOutcome unit (orderOf unit) outcome.2

/-- The actual-capacity source floor follows from the unchanged good-sample mass. -/
lemma source_good_mass_ge {N width : Nat} (bounds : RegisterBounds N width)
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N) (odd : ¬ Even N) :
    ENNReal.ofReal ((1 : Real) / (48 * (width : Real))) ≤
      (sourceDistribution (Probability.Input.ofSemiprimeModel declared) bounds).toOuterMeasure
        {outcome | goodOutcome (width := width) declared outcome} := by
  let input : Input N := Probability.Input.ofSemiprimeModel declared
  let branchFloor := ENNReal.ofReal ((1 : Real) / (3 * (modulusBits N : Real)))
  let kernel := fun sample =>
    (DeclaredSource.outcomePMF bounds (2 * width) (sourceBase input bounds sample)).map
      (fun measurement => (sample, measurement))
  have branches : ∀ sample, ¬ sample ∉ Probability.firstProposalGoodBits declared →
      branchFloor ≤ (kernel sample).toOuterMeasure {outcome |
        goodOutcome (width := width) declared outcome} :=
    by
      intro sample counted
      have member : sample ∈ Probability.firstProposalGoodBits declared := by
        simpa using counted
      obtain ⟨unit, good, parameterEq⟩ :=
        Probability.parameterValue_eq_unitParameter_of_goodBits declared member
      have decoded : (sourceBase input bounds sample).val = Probability.sampledBase unit := by
        change (parameterValue input sample).first.toNat = _
        exact (congrArg (fun value => value.first.toNat) parameterEq).trans rfl
      unfold kernel
      rw [PMF.toOuterMeasure_map_apply]
      refine (outcome_recoverable_ge declared odd bounds (sourceBase input bounds sample)
        unit decoded).trans ?_
      apply PMF.toOuterMeasure_mono
      rintro measurement ⟨recoverable, _support⟩
      exact ⟨unit, good, parameterEq, recoverable⟩
  have combined := PMF.bind_eventProbability_ge_goodMass_mul
    (finiteUniformPMF (Fin (2 ^ residueSamplingBits N))) kernel
    (fun sample => sample ∉ Probability.firstProposalGoodBits declared)
    (goodOutcome (width := width) declared) branchFloor branches
  have weakened : ENNReal.ofReal ((1 : Real) / (48 * (width : Real))) ≤
      Probability.honestAttemptSuccessFloor N := by
    unfold Probability.honestAttemptSuccessFloor sourceSuccessDenominator
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    exact ENNReal.ofReal_le_ofReal
      (CapacityCalibration.shor_floor_capacity_le input.modulusBits_pos (width_fits bounds))
  refine weakened.trans ?_
  rw [Probability.honestAttemptSuccessFloor_eq_product input]
  refine (mul_le_mul_left
    (by simpa using Probability.firstProposalGoodMass_ge_oneSixteenth declared odd)
    branchFloor).trans ?_
  simpa [sourceDistribution, input, kernel, branchFloor] using combined

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery
