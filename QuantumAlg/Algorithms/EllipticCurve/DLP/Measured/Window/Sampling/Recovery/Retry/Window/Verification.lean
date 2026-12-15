/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Continuation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.Validity
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerifiedWeight

/-! # Verified success dominates the measured recovery event on retained retry histories -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit Sampling Sampling.Recovery ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset
open FiniteCyclicDLP.Canonical.Probability (SecretInput)

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private lemma retry_store_weight_le_of_support
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {R : Register} {History : Type} [Fintype History] {shape : CShape}
    (environment : (StoredWordInput.model services).Environment)
    (load windows verify : Circuit (StoredWordInput.model services) ctx ctx)
    (state : State ctx R (services.HiddenState × History))
    (recover accepted : Store ctx → Effect (ctx.register.prod R))
    (read : CInputRef ctx shape) (valid : shape.Value → Prop)
    (loadSupport : CircuitReadSupport environment read valid load)
    (windowSupport : CircuitReadSupport environment read valid windows)
    (checked : ∀ {H : Type} [Fintype H]
      (measured : State ctx R (services.HiddenState × H)), ReadSupport measured read valid →
      measured.effectWeight (fun entry => recover entry.1) ≤
        (verify.execute environment R measured).effectWeight (fun entry => accepted entry.1))
    (initialSupport : ReadSupport state read valid) :
    ((load.seq windows).execute environment R state).effectWeight (fun entry => recover entry.1) ≤
      ((load.seq (windows.seq verify)).execute environment R state).effectWeight
        (fun entry => accepted entry.1) := by
  let loaded := load.execute environment R state
  have loadedRead := loadSupport R History state initialSupport
  have measuredRead := windowSupport R (History × load.Path) loaded loadedRead
  have check := checked (windows.execute environment R loaded) measuredRead
  have measuredWeight := Factory.Prepared.continuation_store_effectWeight load windows
    environment state recover
  have first := Factory.Prepared.continuation_store_effectWeight load (windows.seq verify)
    environment state accepted
  have second := Factory.Prepared.continuation_store_effectWeight windows verify environment
    loaded accepted
  exact measuredWeight.le.trans (check.trans_eq (first.trans second).symm)

private lemma paid_verifier_single_observation
    (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
    {services : ClassicalOracleModel} {R : Register} {History : Type} [Fintype History]
    (environment : (StoredWordInput.model services).Environment)
    (input : CInputRef base (Input.shape w s))
    (witness : Input.Witness w s)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (measured : State (RetryContext base w s empty) R (services.HiddenState × History))
    (valid : ReadSupport measured (retryBorrowedInput base w s empty input)
      (Input.valid witness)) :
    let verify := retryVerify base w s empty services input
    let results := retryResult base w s empty
    let ports := retryVerification base w s empty
    let recover : Store (RetryContext base w s empty) → Bool :=
      recoverableOutcomeEvent (width := s + 4) secret.secret results
    let accepted : Store (RetryContext base w s empty) → Bool :=
      acceptedRead ports.accepted
    measured.effectWeight (fun entry => recordEventEffect _ recover entry.1) ≤
      (verify.execute environment R measured).effectWeight
        (fun entry => recordEventEffect _ accepted entry.1) := by
  intro verify results ports recover accepted
  let borrow := retryBorrowedInput base w s empty input
  exact recoverableOutcome_verified_weight
    (width := w) (scalarWidth := s) witness secret borrow results ports.inverseSuccess
    ports.candidate ports.reconstruction ports.scalarResult ports.accepted
    (retry_verifier_destinations base w s empty (services := services) input)
    environment measured valid

private lemma paid_windows_verified_weight
    (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
    {services : ClassicalOracleModel} {R : Register} {H : Type} [Fintype H]
    (environment : (StoredWordInput.model services).Environment)
    (input : CInputRef base (Input.shape w s))
    (witness : Input.Witness w s)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (state : State (RetryContext base w s empty) R (services.HiddenState × H))
    (valid : ReadSupport state (retryBorrowedInput base w s empty input) (Input.valid witness))
    (windows : Circuit (StoredWordInput.model services) (RetryContext base w s empty)
      (RetryContext base w s empty))
    (support : CircuitReadSupport environment (retryBorrowedInput base w s empty input)
      (Input.valid witness) windows) :
    let load := retryLoad base w s empty services input
    let verify := retryVerify base w s empty services input
    let ports := retryVerification base w s empty
    let recover := recoverableOutcomeEvent secret.secret (retryResult base w s empty)
    ((load.seq windows).execute environment R state).effectWeight
        (fun entry => recordEventEffect _ recover entry.1) ≤
      ((load.seq (windows.seq verify)).execute environment R state).effectWeight
        (fun entry => recordEventEffect _ (acceptedRead ports.accepted) entry.1) := by
  intro load verify ports recover
  let borrowed := retryBorrowedInput base w s empty input
  let initial := retry_load_keeps_valid_input base w s empty environment input witness
  refine retry_store_weight_le_of_support environment load windows verify state
    (recordEventEffect _ recover) (recordEventEffect _ (acceptedRead ports.accepted))
    borrowed (Input.valid witness) initial support ?_ valid
  intro J finite measured ready
  exact @paid_verifier_single_observation base w s empty services R J finite
    environment input witness secret measured ready

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
