/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Actual

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Circuit.Support
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Domain
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Rejected
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.VerifierKeys
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.VerifierFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built

/-! # The actual verifier retains the borrowed input and every original paid row. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit Sampling ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private def readsBoth {a b : CShape} (left : a.Value → Prop) (right : b.Value → Prop)
    (pair : CShape.Value (.product a b)) : Prop :=
  left pair.first ∧ right pair.second

private lemma preserve_second_read {ctx : RuntimeCtx .quantum}
    {Reference : Register} {History : Type} [Fintype History] {services : ClassicalOracleModel}
    {a b : CShape} (first : CInputRef ctx a) (second : CInputRef ctx b)
    (left : a.Value → Prop) (right : b.Value → Prop)
    (code : Circuit (StoredWordInput.model services) ctx ctx)
    (env : (StoredWordInput.model services).Environment)
    (record : CertifiedStoreRecord code env (.product first second) (readsBoth left right)
      second right)
    (state : State ctx Reference (services.HiddenState × History))
    (one : ReadSupport state first left) (two : ReadSupport state second right) :
    ReadSupport (code.execute env Reference state) second right := by
  refine execute_certified_record code env (.product first second) (readsBoth left right)
    second right record state ?_
  intro prior live
  exact ⟨one prior live, two prior live⟩

private lemma read_back_after {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {a b : CShape} (first : CInputRef ctx a) (second : CInputRef ctx b)
    (valid : a.Value → Prop) (allowed : b.Value → Prop) (before after : Store ctx)
    (unchanged : valid (before.read first) → after.read second = before.read second)
    (prior : readsBoth valid allowed (before.read (.product first second))) :
    allowed (after.read second) :=
  (congrArg allowed (unchanged prior.1)).mpr prior.2

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

private lemma certify_observed_read {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {a b : CShape} (code : Circuit model ctx ctx) (environment : model.Environment)
    (input : CInputRef ctx a) (observed : CInputRef ctx b)
    (valid : a.Value → Prop) (allowed : b.Value → Prop)
    (preserved : ∃ record : Store ctx × model.HiddenState →
      (Store ctx × model.HiddenState) × code.Path,
      (∀ (R : Register) {H : Type} [Fintype H]
        (state : State ctx R (model.HiddenState × H)),
        code.execute environment R state = state.mapClassical (fun entry =>
          let result := record (entry.1, entry.2.1)
          (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ original, valid (original.1.read input) →
        (record original).1.1.read observed = original.1.read observed) :
    CertifiedStoreRecord code environment (.product input observed)
      (readsBoth valid allowed) observed allowed := by
  obtain ⟨record, execute, keeps⟩ := preserved
  refine ⟨record, execute, ?_⟩
  intro prior
  exact read_back_after input observed valid allowed prior.1 (record prior).1.1 (keeps prior)

private lemma stored_verifier_frame {ctx : RuntimeCtx .quantum}
    {w s : Nat} {services : ClassicalOracleModel}
    (environment : (StoredWordInput.model services).Environment)
    (witness : Input.Witness w s) (borrowed : CInputRef ctx (Input.shape w s))
    (reads : CInputRef ctx (.fixedVector ((s + 4) + (s + 4)) (.finite 2)))
    (ports : VerificationPorts ctx w s)
    (fresh : Nearest.storedCheckFree (model := StoredWordInput.model services) borrowed
      ports.inverseSuccess ports.candidate ports.reconstruction ports.scalarResult ports.accepted)
    {shape : CShape}
    (observed : CInputRef ctx shape) (allowed : shape.Value → Prop)
    (free : ∀ key ∈ ports.keys, key ∉ observed.storageKeys) :
    CertifiedStoreRecord (candidateVerifier borrowed reads ports (services := services)) environment
      (.product borrowed observed) (readsBoth (Input.valid witness) allowed)
      observed allowed := by
  exact certify_observed_read (candidateVerifier borrowed reads ports (services := services))
    environment borrowed observed (Input.valid witness) allowed
    (Nearest.recover_and_verify_retains_observed_read
      (model := StoredWordInput.model services) environment witness borrowed observed reads
      ports.inverseSuccess ports.candidate ports.reconstruction ports.scalarResult ports.accepted
      fresh free)

private lemma checked_read_support {ctx : RuntimeCtx .quantum}
    {w s : Nat} {services : ClassicalOracleModel} {Reference : Register}
    {History : Type} [Fintype History]
    (environment : (StoredWordInput.model services).Environment)
    (witness : Input.Witness w s) (borrowed : CInputRef ctx (Input.shape w s))
    (reads : CInputRef ctx (.fixedVector ((s + 4) + (s + 4)) (.finite 2)))
    (ports : VerificationPorts ctx w s)
    (state : State ctx Reference (services.HiddenState × History))
    (fresh : Nearest.storedCheckFree (model := StoredWordInput.model services) borrowed
      ports.inverseSuccess ports.candidate ports.reconstruction ports.scalarResult ports.accepted)
    (legal : ReadSupport state borrowed (Input.valid witness)) {shape : CShape}
    (observed : CInputRef ctx shape) (allowed : shape.Value → Prop)
    (free : ∀ key ∈ ports.keys, key ∉ observed.storageKeys)
    (carried : ReadSupport state observed allowed) :
    let verify := candidateVerifier borrowed reads ports (services := services)
    ReadSupport (verify.execute environment Reference state) observed allowed := by
  intro verify
  exact preserve_second_read borrowed observed (Input.valid witness) allowed verify environment
    (stored_verifier_frame environment witness borrowed reads ports fresh observed allowed free)
    state legal carried

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil)
  {services : ClassicalOracleModel} {Reference : Register} {History : Type}
  [historyFinite : Fintype History]
  (environment : (StoredWordInput.model services).Environment)
  (input : CInputRef base (Input.shape capacity scalarWidth))
  (witness : Input.Witness capacity scalarWidth)
  (state : State (RetryContext base capacity scalarWidth empty) Reference
    (services.HiddenState × History))

-- The proof relates full verifier records to prior stores.
private lemma retry_verify_keeps_original_observed_read
    (legal : ReadSupport state (retryBorrowedInput base capacity scalarWidth empty input)
      (Input.valid witness)) {shape : CShape}
    (observed : CInputRef (RetryContext base capacity scalarWidth empty) shape)
    (allowed : shape.Value → Prop)
    (free : ∀ key ∈ (retryVerification base capacity scalarWidth empty).keys,
      key ∉ observed.storageKeys)
    (carried : ReadSupport state observed allowed) :
    let verify := retryVerify base capacity scalarWidth empty services input
    ReadSupport (verify.execute environment Reference state) observed allowed := by
  intro verify
  classical
  let borrowed := retryBorrowedInput base capacity scalarWidth empty input
  let ports := retryVerification base capacity scalarWidth empty
  let reads := pairedRecoveryInput (retryResult base capacity scalarWidth empty)
  let fresh := verificationPorts_free (services := services)
    (originalRetainedRead base capacity scalarWidth empty input)
  exact checked_read_support environment witness borrowed reads ports state fresh
    legal observed allowed free carried

variable (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))

-- The proof specializes read support at every paid-row index.
private lemma retry_verify_preserves_original_paid_prefix
    (admitted : PaidRetryPrefix base capacity scalarWidth empty params within odd nontrivial
      (services := services) (Reference := Reference) input witness state) :
    let verify := retryVerify base capacity scalarWidth empty services input
    PaidRetryPrefix base capacity scalarWidth empty params within odd nontrivial
      (services := services) (Reference := Reference) input witness
      (verify.execute environment Reference state) := by
  intro verify
  unfold PaidRetryPrefix at admitted ⊢
  let borrowed := retryBorrowedInput base capacity scalarWidth empty input
  let protect {shape : CShape} :=
    retry_verify_keeps_original_observed_read base capacity scalarWidth empty
      environment input witness state admitted.1 (shape := shape)
  let fresh := verificationPorts_free (services := services)
    (originalRetainedRead base capacity scalarWidth empty input)
  refine ⟨protect borrowed (Input.valid witness) fresh.2 admitted.1, ?_⟩
  intro row
  let read := retryPaidTableOperand base capacity scalarWidth empty params within odd
    nontrivial row
  let allowed := RetryPaidOperandDomain capacity scalarWidth witness row
  exact protect read allowed
    (fun _ allocated => retry_verifier_keys_avoid_original_paid_operand base capacity scalarWidth
      empty params within odd nontrivial row allocated) (admitted.2 row)

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
