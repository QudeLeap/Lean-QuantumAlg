/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Round.Correctness
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Output.Certified
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped.Law
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.CalibratedMass

/-! # Checked output and the successful atom of the physical sparse retry run -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution (OracleInput)
open FiniteCyclicDLP.Canonical.Probability (SecretInput)
open Query.Sparse.Source.PreparedReset (PositiveReadDomain FirstWindowLargeOrder)
open Sampling.Recovery (CertifiedRetryOutput)

noncomputable section

private def VerifiedSparseOutput {w s : Nat}
    (witness : ClassicalRoutines.EllipticCurve.Input.Witness w s)
    (μ : PMF (Sampling.Recovery.retryOutputShape s).Value) (count : Nat) (threshold : ℝ) : Prop :=
  (∀ value ∈ μ.support, CertifiedRetryOutput witness value) ∧
    μ .optionNone ≤ ENNReal.ofReal ((1 - threshold) ^ count)

/-- All nonempty certified outputs identify the same scalar. -/
private lemma verified_sparse_success {w s : Nat}
    {witness : ClassicalRoutines.EllipticCurve.Input.Witness w s}
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    {observed : PMF (Sampling.Recovery.retryOutputShape s).Value} {count : Nat} {threshold : ℝ}
    (bounded : threshold ≤ 1) (checked : VerifiedSparseOutput witness observed count threshold) :
    ENNReal.ofReal (1 - (1 - threshold) ^ count) ≤
      observed (.optionSome (CShape.wordOfNat (Nat.add s 4) secret.secret.val)) :=
  certified_retry_success_bound witness secret observed
    (fun value live => checked.1 value ((PMF.mem_support_iff _ _).mpr live))
    ((1 - threshold) ^ count) (pow_nonneg (sub_nonneg.mpr bounded) count) checked.2

section

variable (w s : Nat) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) w)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  {services : ClassicalOracleModel}
  (environment : (EncodedBit.StoredWordInput.model services).Environment)
  {R : Register} (entry : OracleInput services (sparseRoundBase w s) R)

private def sparse_scoped_distribution (count : Nat) :
    PMF (Sampling.Recovery.retryOutputShape s).Value :=
  let run := scopedRetryRun (sparseRoundBase w s) w s (sparseRoundEmpty w s)
    params within odd nontrivial services (sparseReflection w params within)
    (sparseRoundInput w s) count
  run.outputDistribution environment entry

end

/-- A checked output law always concerns this run on the supplied input and reference. -/
private def ScopedOutputLaw : Prop :=
  ∀ (w s : Nat) (params : Arithmetic.Sparse.Parameters)
    (within : Nat.le (Arithmetic.Sparse.width params) w)
    (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
    (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
    {services : ClassicalOracleModel}
    (environment : (EncodedBit.StoredWordInput.model services).Environment)
    {R : Register} (entry : OracleInput services (sparseRoundBase w s) R)
    (witness : ClassicalRoutines.EllipticCurve.Input.Witness w s),
    PositiveReadDomain (Execution.State.skip entry.state) (sparseRoundInput w s)
      (ClassicalRoutines.EllipticCurve.Input.valid witness) →
    FirstWindowLargeOrder witness →
    Arithmetic.Sparse.modulus params = witness.curve.field.modulus →
    ∀ (count : Nat) {threshold : ℝ}, threshold ≤ 1 →
      threshold ≤ Factory.Prepared.calibratedPaidMean witness →
      VerifiedSparseOutput witness (sparse_scoped_distribution w s params within odd nontrivial
        environment entry count) count threshold

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
