/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Geometric
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Window.Distribution

/-! # Success for the actual generated run on every admissible caller -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime

open Execution (OracleInput)
open PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Query.Sparse.Source (solves_window_input ScopedOutputLaw VerifiedSparseOutput
  sparse_scoped_distribution)
open Query.Sparse.Source.PreparedReset (FirstWindowLargeOrder)

noncomputable section

variable (F : Field) (s : Nat) (env : model.Environment)
  {R : Register} (input : OracleInput .empty (pre F s) R)
  (witness : ClassicalRoutines.EllipticCurve.Input.Witness F.w s)
  (valid : domain F s witness input.caller.localState)

private lemma measured_distribution_eq (later : Nat) :
    measuredLaw F s env input later =
      @sparse_scoped_distribution F.w s F.params F.within F.odd F.nontrivial
        .empty env R input (later + 1) := rfl

include valid

private lemma checked_measured_law (law : ScopedOutputLaw) (large : FirstWindowLargeOrder witness)
    (later : Nat) (threshold : ℝ) (bounded : threshold ≤ 1)
    (lower : threshold ≤ Factory.Prepared.calibratedPaidMean witness) :
    VerifiedSparseOutput witness (measuredLaw F s env input later) (later + 1) threshold := by
  rw [measured_distribution_eq]
  let initial := @admitted F s R input witness valid
  let consistent := Eq.trans F.modulus (Eq.symm valid.1)
  exact @law F.w s F.params F.within F.odd F.nontrivial .empty env R
    input witness initial large consistent (later + 1) threshold bounded lower

lemma measured_guarantee_of_law (law : ScopedOutputLaw) : MeasuredGuarantee F s env input witness :=
  @checked_measured_law F s env R input witness valid law

lemma quarter_success_of_law (law : ScopedOutputLaw) (count : Nat) :
    1 - ENNReal.ofReal ((3 / 4 : ℝ) ^ count) ≤
      ((run F s count).relationalDistribution env input).toOuterMeasure
        {pair | solves_window_input witness pair.2} := by
  have checked := quarter_law F s env input witness valid
    (measured_guarantee_of_law F s env input witness valid law) count
  exact success_of_law F s env input witness count _ checked.1 checked.2

lemma strong_success_of_law (law : ScopedOutputLaw)
    (bounds : Factory.Prepared.WindowOffsetBounds witness.instanceData.subgroupOrder s)
    (count : Nat) :
    1 - ENNReal.ofReal ((1 / 5 : ℝ) ^ count) ≤
      ((run F s count).relationalDistribution env input).toOuterMeasure
        {pair | solves_window_input witness pair.2} := by
  have checked := strong_law F s env input witness valid
    (measured_guarantee_of_law F s env input witness valid law) bounds count
  exact success_of_law F s env input witness count _ checked.1 checked.2

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime
