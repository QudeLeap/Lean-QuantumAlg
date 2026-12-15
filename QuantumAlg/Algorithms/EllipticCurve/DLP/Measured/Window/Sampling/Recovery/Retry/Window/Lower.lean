/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Phase.Step
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Window.Rounds
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Columns
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Window.Observation
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Window.Verification
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Reload
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Round.Quarter
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Preparation.Continuation

/-! # Success of the retained sparse retry from a paid prefix -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution (State Store recordEventEffect)
open Sampling (schedule sequenceCode recoverableOutcomeEvent)
open FiniteCyclicDLP.Canonical.Probability (SecretInput)
open Query.Sparse.Source.PreparedReset (FirstWindowLargeOrder)

noncomputable section

attribute [local irreducible] Sampling.windowCount Circuit.execute Circuit.pathFintype

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters) (within : Nat.le (Arithmetic.Sparse.width params) w)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  {services : ClassicalOracleModel} {R : Register}
  (environment : (EncodedBit.StoredWordInput.model services).Environment)
  (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w s))
  (witness : ClassicalRoutines.EllipticCurve.Input.Witness w s)
  (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
  (modulus : @AffineFieldMatches w s params witness)
  (large : @FirstWindowLargeOrder w s witness)
  {H : Type} [finite : Fintype H]
  (state : State (RetryContext base w s empty) R (Prod services.HiddenState H))
  (valid : PaidRetryPrefix base w s empty params within odd nontrivial
    (services := services) (Reference := R) input witness state)

private def SparseLoadedBound : Prop :=
    let load := retryLoad base w s empty services input
    let windows := sequenceCode (retryWindow base w s empty params within odd nontrivial services)
      (schedule (Nat.add s 4))
    let observe := sparseRecoveryEffect (Reference := R) secret.secret (retryResult base w s empty)
    let read := (retryRawWrite base w s empty).toCStorageRef
    let live := RetryContext base w s empty
    let carried := @instFintypeProd H load.Path finite (Circuit.pathFintype load)
    let loaded := @Circuit.execute (EncodedBit.StoredWordInput.model services) live live true load
      environment R H finite state
    @Factory.Prepared.BasisContinuationBound live live services R
      (Prod H load.Path) carried windows environment loaded
      observe (retry_raw_point_basis base w s empty)
      (fun store => Factory.Prepared.calibratedPayoff witness (store.read (.storage read)))

include modulus large valid in
private lemma sparse_retry_measured_bound :
    @SparseLoadedBound base w s empty params within odd nontrivial services R
      environment input witness secret H finite state := by
  unfold SparseLoadedBound
  intro load windows observe read live carried loaded record positive reference
  let legal := actual_retry_load_has_legal_offset base w s empty environment input witness
    state valid.1 record positive
  let prepared := actual_retry_load_keeps_paid_rows base w s empty params within odd nontrivial
    environment input witness state valid.1 valid.2
  let rows := @actual_paid_rows_from_retry_record base w s empty params within odd nontrivial
    witness record.1 (fun index => prepared index record positive)
  let observed := @retry_measured_weight base w s empty params within odd nontrivial services
    environment R witness (Prod H load.Path) carried record secret legal rows.down
  let columns := @sparse_retry_columns base w s empty params within odd nontrivial services
    environment R witness (record.1.read (.storage read)) modulus large legal
  exact @runtime_payoff_le w s R witness secret _ _ (observed.down columns) reference

include modulus large secret in
private lemma sparse_paid_verified_rounds
    {threshold : ℝ} (lower : threshold ≤ Factory.Prepared.calibratedPaidMean witness) :
    VerifiedPaidRounds base w s empty params within odd nontrivial
      (R := R) environment input witness threshold := by
  intro K finiteK state valid
  let windows := sequenceCode (retryWindow base w s empty params within odd nontrivial services)
    (schedule (Nat.add s 4))
  let event := recoverableOutcomeEvent secret.secret (retryResult base w s empty)
  let observe := recordEventEffect ((RetryContext base w s empty).register.prod R) event
  let measured := sparse_retry_measured_bound base w s empty params within odd nontrivial
    environment input witness secret modulus large state valid
  let paid := Sampling.Recovery.restart_calibrated_continuation_apply base w s empty
    environment input witness state windows observe valid.1 lower measured
  let support := retry_windows_keep_borrowed base w s empty params within odd nontrivial
    environment witness.curve.field input (ClassicalRoutines.EllipticCurve.Input.valid witness)
  exact paid.down.trans (paid_windows_verified_weight base w s empty environment input witness
    secret state valid.1 windows support)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
