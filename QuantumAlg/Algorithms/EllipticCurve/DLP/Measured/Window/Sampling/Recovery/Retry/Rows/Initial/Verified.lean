/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Circuit.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Rejected
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.VerifierKeys
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.VerifierFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Initial.Operand
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.BorrowedInput

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Round.Correctness
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Rows.Initial.Sample
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Initial.Reserve
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.VerifiedPrefix

/-! # The actual first verified attempt initializes the original paid retry invariant. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit Sampling ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  {services : ClassicalOracleModel} {Reference : Register}
  {History : Type} [historyFinite : Fintype History]
  (environment : (StoredWordInput.model services).Environment)
  (input : CInputRef base (Input.shape capacity scalarWidth))
  (witness : Input.Witness capacity scalarWidth)

-- The opening split fixes the intermediate execution contexts and path records.
private lemma sparse_verified_opening_split :
    let opening := sparseVerifiedFirstRound base capacity scalarWidth empty params within odd
      nontrivial services input
    let sample := sparseRoundSampling base capacity scalarWidth empty params within odd
      nontrivial services input
    let reserve := original_verifier_reservation base capacity scalarWidth empty
      (services := services)
    let verify := retryVerify base capacity scalarWidth empty services input
    opening = sample.seq (reserve.seq verify) :=
  rfl

attribute [local irreducible] Circuit.execute Circuit.pathFintype

-- The verified prefix proof transports the sampled invariant through the actual verifier.
private lemma retry_original_first_verified_initializes_paid_prefix
    (state : State base Reference (services.HiddenState × History))
    (legal : PositiveReadDomain state input (Input.valid witness))
    (large : FirstWindowLargeOrder witness) :
    let opening := sparseVerifiedFirstRound base capacity scalarWidth empty params within odd
      nontrivial services input
    PaidRetryPrefix base capacity scalarWidth empty params within odd nontrivial
      (services := services) (Reference := Reference) input witness
      (opening.execute environment Reference state) := by
  intro opening
  let sample := sparseRoundSampling base capacity scalarWidth empty params within odd
    nontrivial services input
  let reserve := original_verifier_reservation base capacity scalarWidth empty
    (services := services)
  let verify := retryVerify base capacity scalarWidth empty services input
  let sampled := sample.execute environment Reference state
  let reserved := reserve.execute environment Reference sampled
  have retained := sparse_round_sampling_input_support base capacity scalarWidth empty params
    within odd nontrivial services witness input environment Reference state legal large
  let measure (row : WindowIndex (scalarWidth + 4)) :=
    sampled_first_round_keeps_operand base capacity scalarWidth empty params within odd
      nontrivial environment input witness state legal large row
  have prepared := retry_original_reservation_supplies_paid_prefix
    base capacity scalarWidth empty params within odd nontrivial environment input witness
    sampled retained measure
  have verified := retry_verify_preserves_original_paid_prefix base capacity scalarWidth empty
    environment input witness reserved params within odd nontrivial prepared
  let split := sparse_verified_opening_split base capacity scalarWidth empty params within
    odd nontrivial (services := services) input
  unfold PaidRetryPrefix RetryPaidRows at verified ⊢
  constructor
  · let observed := retryBorrowedInput base capacity scalarWidth empty input
    let allowed := Input.valid witness
    let keeps := input_support_seq_three sample reserve verify environment state observed
      allowed verified.1
    exact (congrArg (InputSupportAfter environment state observed allowed) split).mpr keeps
  · intro row
    let observed := retryPaidTableOperand base capacity scalarWidth empty params within odd
      nontrivial row
    let allowed := RetryPaidOperandDomain capacity scalarWidth witness row
    let keeps := input_support_seq_three sample reserve verify environment state observed
      allowed (verified.2 row)
    exact (congrArg (InputSupportAfter environment state observed allowed) split).mpr keeps

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
