/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Round.Correctness
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Geometric
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Verifier
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.Load
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.Validity
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built

/-! # The same stored-order verifier certifies the opening and every later attempt -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve PreparedReset
open Sampling Sampling.Recovery

attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params)) {services : ClassicalOracleModel}
  (environment : (StoredWordInput.model services).Environment)
  (source : CInputRef base (Input.shape capacity scalarWidth))
  (witness : Input.Witness capacity scalarWidth)

private abbrev actualSample :=
  sparseRoundSampling base capacity scalarWidth empty params within odd nontrivial services source

private abbrev retainVerifier :=
  RetainedCells.allocate (model := StoredWordInput.model services)
    (retryPrefix base capacity scalarWidth empty) (Sampling.verificationShapes capacity scalarWidth)

private lemma first_attempt_split :
    firstAttempt base capacity scalarWidth empty params within odd nontrivial
      (services := services) source =
    (actualSample base capacity scalarWidth empty params within odd nontrivial
      (services := services) source).seq
      ((retainVerifier base capacity scalarWidth empty (services := services)).seq
        (retryVerify base capacity scalarWidth empty services source)) := rfl

private def InitialBorrowedSupport {R : Register} {H : Type} [Fintype H]
    (state : State base R (services.HiddenState × H)) : Prop :=
  InputSupportAfter environment state (Borrowed base capacity scalarWidth empty source)
    (Input.valid witness)
    (firstAttempt base capacity scalarWidth empty params within odd nontrivial
      (services := services) source)

private lemma retained_sample_reads {R : Register} {H : Type} [Fintype H]
    (state : State base R (services.HiddenState × H))
    (legal : PositiveReadDomain state source (Input.valid witness))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth) :
    let sample := actualSample base capacity scalarWidth empty params within odd nontrivial
      (services := services) source
    let reserve := retainVerifier base capacity scalarWidth empty (services := services)
    ReadSupport (reserve.execute environment R (sample.execute environment R state))
      (Borrowed base capacity scalarWidth empty source) (Input.valid witness) := by
  intro sample reserve
  let firstRead := originalRetainedRead base capacity scalarWidth empty source
  let valid := Input.valid witness
  let sampled := sample.execute environment R state
  have sampleSupport : ReadSupport sampled firstRead valid :=
    sparse_round_sampling_input_support base capacity scalarWidth empty
      params within odd nontrivial services witness source environment R state legal large
  exact Sampling.reserve_input_support (Sampling.verificationShapes capacity scalarWidth)
    environment sampled firstRead valid sampleSupport

private lemma opening_window_records {R : Register} {H : Type} [Fintype H]
    (state : State base R (services.HiddenState × H))
    (legal : PositiveReadDomain state source (Input.valid witness))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth) :
    let first := firstAttempt base capacity scalarWidth empty params within odd nontrivial
      (services := services) source
    let returned := first.execute environment R state
    ReadSupport returned (Borrowed base capacity scalarWidth empty source) (Input.valid witness) ∧
      ReadSupport returned (retryCandidate base capacity scalarWidth empty)
        (CertifiedCandidate witness) := by
  let sample := actualSample base capacity scalarWidth empty params within odd nontrivial
    (services := services) source
  let reserve := retainVerifier base capacity scalarWidth empty (services := services)
  have ready := retained_sample_reads base capacity scalarWidth empty params within odd nontrivial
    environment source witness state legal large
  exact verified_window_records base capacity scalarWidth empty environment source witness
    state sample reserve ready

private lemma initial_attempt_keeps_borrowed {R : Register} {H : Type} [Fintype H]
    (state : State base R (services.HiddenState × H))
    (legal : PositiveReadDomain state source (Input.valid witness))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth) :
    InitialBorrowedSupport base capacity scalarWidth empty params within odd nontrivial
      environment source witness state := by
  exact (opening_window_records base capacity scalarWidth empty params within odd nontrivial
    environment source witness state legal large).1

private lemma pending_window_records {R : Register} {H : Type} [Fintype H]
    (state : State (RetryBank base capacity scalarWidth empty) R (services.HiddenState × H))
    (legal : ReadSupport state (Borrowed base capacity scalarWidth empty source)
      (Input.valid witness)) :
    let pending := pendingAttempt base capacity scalarWidth empty params within odd nontrivial
      (services := services) source
    let returned := pending.execute environment R state
    ReadSupport returned (Borrowed base capacity scalarWidth empty source) (Input.valid witness) ∧
      ReadSupport returned (retryCandidate base capacity scalarWidth empty)
        (CertifiedCandidate witness) := by
  let load := retryLoad base capacity scalarWidth empty services source
  let windows := sequenceCode (retryWindow base capacity scalarWidth empty params within
    odd nontrivial services) (schedule (scalarWidth + 4))
  have loaded := retry_load_keeps_valid_input base capacity scalarWidth empty environment
    source witness R H state legal
  have ready := retry_windows_keep_borrowed base capacity scalarWidth empty params within
    odd nontrivial environment witness.curve.field source (Input.valid witness)
    R (H × load.Path) (load.execute environment R state) loaded
  exact verified_window_records base capacity scalarWidth empty environment source witness
    state load windows ready

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
