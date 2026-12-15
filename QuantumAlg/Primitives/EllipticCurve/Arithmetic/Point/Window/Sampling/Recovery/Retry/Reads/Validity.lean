/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.Verify
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.Load
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Geometric
import all QuantumAlg.Core.Execution.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built

/-! # A supported retry keeps the same original input on both actual decision arms -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native
open Query.Sparse.Source.PreparedReset

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = [])
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params) {services : ClassicalOracleModel}
  (environment : (StoredWordInput.model services).Environment)
  (input : CInputRef base (Input.shape capacity scalarWidth))
  (witness : Input.Witness capacity scalarWidth)

private abbrev Borrowed :=
  retryBorrowedInput base capacity scalarWidth empty input

private abbrev Verification :=
  retryVerification base capacity scalarWidth empty

private lemma retry_verifier_destinations :
    let read := Borrowed base capacity scalarWidth empty input
    let ports := Verification base capacity scalarWidth empty
    Nearest.storedCheckFree (model := StoredWordInput.model services) read
      ports.inverseSuccess ports.candidate ports.reconstruction ports.scalarResult ports.accepted :=
  Sampling.verificationPorts_free (services := services)
    (originalRetainedRead base capacity scalarWidth empty input)

private lemma verifier_read_support {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (environment : (StoredWordInput.model services).Environment)
    {shape : CShape} (input : CInputRef ctx shape) (valid : shape.Value → Prop)
    (code : Circuit (StoredWordInput.model services) ctx ctx)
    (keeps : Nearest.KeepsLegalInput code environment input valid) :
    CircuitReadSupport environment input valid code :=
  fun reference _ _ state admitted => keeps reference state admitted

private lemma retry_verify_keeps_valid :
    CircuitReadSupport environment (Borrowed base capacity scalarWidth empty input)
      (Input.valid witness) (retryVerify base capacity scalarWidth empty services input) := by
  let ctx := RetryContext base capacity scalarWidth empty
  let ports := Verification base capacity scalarWidth empty
  let borrowed : CInputRef ctx (Input.shape capacity scalarWidth) :=
    Borrowed base capacity scalarWidth empty input
  let samples := Sampling.pairedRecoveryInput (retryResult base capacity scalarWidth empty)
  let verify : Circuit (StoredWordInput.model services) ctx ctx :=
    retryVerify base capacity scalarWidth empty services input
  have free := retry_verifier_destinations base capacity scalarWidth empty
    (services := services) input
  have check := Nearest.recoverAndVerifyStored_keeps_legal_input
    (model := StoredWordInput.model services) (ctx := ctx) environment witness borrowed samples
    ports.inverseSuccess ports.candidate ports.reconstruction ports.scalarResult ports.accepted free
  exact verifier_read_support environment borrowed (Input.valid witness) verify check

private lemma pending_attempt_keeps_valid :
    CircuitReadSupport environment (retryBorrowedInput base capacity scalarWidth empty input)
      (Input.valid witness)
      (pendingAttempt base capacity scalarWidth empty params within odd nontrivial
        (services := services) input) := by
  let borrowed := retryBorrowedInput base capacity scalarWidth empty input
  let preserve := circuit_seq_read_support (allowAllocation := true) environment borrowed
    (Input.valid witness)
  let load := retry_load_keeps_valid_input base capacity scalarWidth empty environment input witness
  let windows := retry_windows_keep_borrowed base capacity scalarWidth empty params within odd
    nontrivial environment witness.curve.field input (Input.valid witness)
  let verify := retry_verify_keeps_valid base capacity scalarWidth empty environment input witness
  exact preserve _ _ load (preserve _ _ windows verify)

private lemma false_selection_keeps_borrowed {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {R : Register} {H : Type} [Fintype H] {shape : CShape}
    (read : CInputRef ctx shape) (valid : shape.Value → Prop)
    (state : State ctx R (services.HiddenState × H)) (decision : Store ctx → Bool)
    (supported : ReadSupport state read valid) :
    ReadSupport (state.selectClassical (fun entry => decision entry.1) false) read valid :=
  Sampling.Recovery.failed_input_support (model := StoredWordInput.model services)
    state decision (fun store => valid (store.read read)) supported

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
