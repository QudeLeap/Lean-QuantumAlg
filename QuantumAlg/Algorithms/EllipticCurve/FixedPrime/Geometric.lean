/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Distribution
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Output.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.CalibratedMass

import Mathlib.Tactic.NormNum

/-! # From the measured branch to the checked output law, including zero attempts -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Query.Sparse.Source Query.Sparse.Source.PreparedReset Sampling.Recovery

noncomputable section

variable (F : Field) (s : Nat) (env : model.Environment)
  {R : Register} (input : OracleInput .empty (pre F s) R) (witness : Input.Witness F.w s)
  (valid : domain F s witness input.caller.localState)

/-- An assertion about the actual measured run after the order decision. -/
def MeasuredGuarantee : Prop :=
  FirstWindowLargeOrder witness → ∀ (later : Nat) (threshold : ℝ), threshold ≤ 1 →
    threshold ≤ Factory.Prepared.calibratedPaidMean witness →
      let μ := measuredLaw F s env input later
      (∀ value ∈ μ.support, CertifiedRetryOutput witness value) ∧
        μ .optionNone ≤ ENNReal.ofReal ((1 - threshold) ^ (later + 1))

variable (measured : MeasuredGuarantee F s env input witness)

include valid measured

lemma geometric_law (threshold : ℝ) (bounded : threshold ≤ 1)
    (lower : FirstWindowLargeOrder witness →
      threshold ≤ Factory.Prepared.calibratedPaidMean witness)
    (count : Nat) :
    let μ := law F s env input count
    (∀ value ∈ μ.support, CertifiedRetryOutput witness value) ∧
      μ .optionNone ≤ ENNReal.ofReal ((1 - threshold) ^ count) := by
  cases count with
  | zero =>
    refine ⟨certified_pure_none witness _ (zero_law F s env input), ?_⟩
    rw [pow_zero, ENNReal.ofReal_one]
    exact PMF.coe_le_one _ _
  | succ later =>
    exact checked_law F s env input witness valid later _
      (fun large => measured large later threshold bounded (lower large))

lemma quarter_law (count : Nat) :
    let μ := law F s env input count
    (∀ value ∈ μ.support, CertifiedRetryOutput witness value) ∧
      μ .optionNone ≤ ENNReal.ofReal ((3 / 4 : ℝ) ^ count) := by
  have h := geometric_law F s env input witness valid measured (1 / 4) (by norm_num)
    (Factory.Prepared.calibratedPayoff_paid_quarter witness) count
  rwa [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h

lemma strong_law (bounds : Factory.Prepared.WindowOffsetBounds witness.instanceData.subgroupOrder s)
    (count : Nat) :
    let μ := law F s env input count
    (∀ value ∈ μ.support, CertifiedRetryOutput witness value) ∧
      μ .optionNone ≤ ENNReal.ofReal ((1 / 5 : ℝ) ^ count) := by
  have h := geometric_law F s env input witness valid measured (4 / 5) (by norm_num)
    (fun _ => Factory.Prepared.calibratedPayoff_paid_four_fifths witness bounds) count
  rwa [show (1 : ℝ) - 4 / 5 = 1 / 5 by norm_num] at h

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime
