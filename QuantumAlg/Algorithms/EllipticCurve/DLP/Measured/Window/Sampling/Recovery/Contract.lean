/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Verifier
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Pack
import all QuantumAlg.Core.Algorithm.AlgorithmRun.Prefix
import all QuantumAlg.Util.PMF
import all QuantumAlg.Util.Real.Geometric
import all QuantumAlg.Util.Real.CapacityCalibration

import Mathlib.Tactic.NormNum

/-! # A single scalar-solving event and calibrated retry count -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling Sampling.Recovery

/-- Only a bounded scalar satisfying the original point equation is a success. -/
private def solves_window_input {w s : Nat} (witness : Input.Witness w s) :
    (retryOutputShape s).Value → Prop
  | .optionNone => False
  | .optionSome word => CertifiedScalar witness word.toNat

private lemma certified_output_probability {w s : Nat} (witness : Input.Witness w s)
    (law : PMF (retryOutputShape s).Value)
    (certified : ∀ value ∈ law.support, CertifiedRetryOutput witness value) :
    law.toOuterMeasure {value | solves_window_input witness value} = 1 - law .optionNone := by
  rw [PMF.eventProbability_eq_one_sub_complement]
  have failure : law.toOuterMeasure {value | ¬ solves_window_input witness value} =
      law.toOuterMeasure {CShape.Value.optionNone} := by
    apply law.toOuterMeasure_apply_eq_of_inter_support_eq
    ext value
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    apply and_congr_left
    intro live
    cases value with
    | optionNone => simp [solves_window_input]
    | optionSome word =>
      have solved : solves_window_input witness (.optionSome word) := certified _ live
      simp [solved]
  rw [failure, PMF.toOuterMeasure_apply_singleton]

private def window_retry_count (target : ℝ) : Nat :=
  ⌈Real.log target / Real.log (3 / 4 : ℝ)⌉₊

private lemma window_retry_count_zero {target : ℝ} (large : 1 ≤ target) :
    window_retry_count target = 0 :=
  CapacityCalibration.natCeil_logRatio_zero_of_one_le (by norm_num) (by norm_num) large

/-- Calibration applies to every failure target, including the zero-round regime. -/
lemma calibrated_window_success {target : ℝ} (positive : 0 < target) :
    1 - ENNReal.ofReal target ≤
      1 - ENNReal.ofReal ((3 / 4 : ℝ) ^ window_retry_count target) :=
  tsub_le_tsub_left (ENNReal.ofReal_le_ofReal
    (RealLog.pow_natCeil_logRatio_le (failure := (3 / 4 : ℝ))
      (by norm_num) (by norm_num) positive)) 1

/-- The count vanishes exactly when an always-empty result suffices. -/
lemma window_retry_count_eq_zero_iff {target : ℝ} (positive : 0 < target) :
    window_retry_count target = 0 ↔ 1 ≤ target := by
  refine ⟨fun zero => ?_, window_retry_count_zero⟩
  by_contra larger
  have pos : 0 < window_retry_count target :=
    RealLog.natCeil_logRatio_pos (failure := (3 / 4 : ℝ))
      (by norm_num) (by norm_num) positive (lt_of_not_ge larger)
  exact (Nat.ne_of_gt pos) zero

variable (capacity scalarWidth : Nat) {Reference : Register}
  (witness : Input.Witness capacity scalarWidth)

private lemma solved_projection {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    (run : AlgorithmRun model pre post (retryOutputShape scalarWidth))
    (execution : model.Environment) (offered : OracleInput model.classicalOracles pre Reference) :
    (run.relationalDistribution execution offered).toOuterMeasure
        {pair | solves_window_input witness pair.2} =
      (run.outputDistribution execution offered).toOuterMeasure
        {value | solves_window_input witness value} := by
  have actual := PMF.toOuterMeasure_map_apply Prod.snd
    (run.relationalDistribution execution offered) {value | solves_window_input witness value}
  rw [AlgorithmRun.relationalDistribution_map_output] at actual
  exact actual.symm

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
