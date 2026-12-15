/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Accepted
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Probability

/-! # Geometric failure through the actual initialization, retry, and final output -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve Sampling.Recovery

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = [])
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params) {services : ClassicalOracleModel}
  (environment : (StoredWordInput.model services).Environment) {R : Register}
  (source : CInputRef base (Input.shape capacity scalarWidth))

private abbrev RetryBank := RetryContext base capacity scalarWidth empty

private def decisionRead : Store (RetryBank base capacity scalarWidth empty) → Bool :=
  fun store => (store.read (retryAccepted base capacity scalarWidth empty)).toBool

private def firstAttempt :
    Circuit (StoredWordInput.model services) base (RetryBank base capacity scalarWidth empty) :=
  sparseVerifiedFirstRound base capacity scalarWidth empty params within odd nontrivial
    services source

private def laterAttempt :
    Circuit (StoredWordInput.model services) (RetryBank base capacity scalarWidth empty)
      (RetryBank base capacity scalarWidth empty) :=
  sparseLaterRound base capacity scalarWidth empty params within odd nontrivial services source

private def pendingAttempt :
    Circuit (StoredWordInput.model services) (RetryBank base capacity scalarWidth empty)
      (RetryBank base capacity scalarWidth empty) :=
  let windows := Sampling.sequenceCode
    (retryWindow base capacity scalarWidth empty params within odd nontrivial services)
    (Sampling.schedule (scalarWidth + 4))
  (retryLoad base capacity scalarWidth empty services source).seq
    (windows.seq (retryVerify base capacity scalarWidth empty services source))

private lemma laterAttempt_decides :
    laterAttempt base capacity scalarWidth empty params within odd nontrivial
        (services := services) source =
      .ifBit (retryAccepted base capacity scalarWidth empty) (.id _)
        (pendingAttempt base capacity scalarWidth empty params within odd nontrivial source) :=
  rfl

private lemma laterAccepted_sticky {H : Type} [Fintype H]
    (before : State (RetryBank base capacity scalarWidth empty) R (services.HiddenState × H)) :
    let code := laterAttempt base capacity scalarWidth empty params within odd nontrivial source
    let read := decisionRead base capacity scalarWidth empty
    let accepted := before.selectClassical (fun original => read original.1) true
    ∀ returned, 0 < ((code.execute environment R accepted).block returned).mass →
      read returned.1 = true := by
  rw [laterAttempt_decides]
  exact Circuit.retry_accepted_stable environment (retryAccepted base capacity scalarWidth empty)
    (pendingAttempt base capacity scalarWidth empty params within odd nontrivial source) before

private def observedGain {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {R : Register} {H : Type} [Fintype H]
    (environment : model.Environment) (read : Store ctx → Bool)
    (code : Circuit model ctx ctx) (success : ℝ)
    (before : State ctx R (model.HiddenState × H)) : Prop :=
  let remaining := before.selectClassical (fun original => read original.1) false
  remaining.mass * success ≤ (code.execute environment R remaining).effectWeight
    (fun entry => acceptedEffect read true entry.1)

private def rejectedAfterRetries {model : ExecutionModel}
    {origin ctx : RuntimeCtx model.kind} {R : Register} {H : Type} [Fintype H]
    (initial : State origin R (model.HiddenState × H)) (first : Circuit model origin ctx)
    (later : Circuit model ctx ctx) (environment : model.Environment)
    (read : Store ctx → Bool) (laterCount : Nat) : ℝ :=
  ((first.seq (Circuit.forRange laterCount fun _ => later)).execute environment R
    initial).effectWeight (fun entry => acceptedEffect read false entry.1)

variable (input : OracleInput services base R)

private lemma attemptedFailure_eq_rejectedAfterRetries (laterCount : Nat) :
    attemptedFailure base capacity scalarWidth empty params within odd nontrivial environment source
      input laterCount =
      rejectedAfterRetries (initialRetryState base input)
        (firstAttempt base capacity scalarWidth empty params within odd nontrivial source)
        (laterAttempt base capacity scalarWidth empty params within odd nontrivial source)
        environment (decisionRead base capacity scalarWidth empty) laterCount :=
  rfl

/-- Any bound on the actual remaining rejected mass bounds the declared empty output. -/
private lemma sparsePositiveRetryRun_failure_of_mass (laterCount : Nat) (bound : ℝ)
    (failure : attemptedFailure base capacity scalarWidth empty params within odd nontrivial
      environment source input laterCount ≤ bound) :
    noneProbability (sparsePositiveRetryRun base capacity scalarWidth empty params within odd
      nontrivial services source laterCount) environment input ≤ ENNReal.ofReal bound :=
  (sparsePositiveRetryRun_none_mass base capacity scalarWidth empty params within odd nontrivial
    environment source input laterCount).le.trans (ENNReal.ofReal_le_ofReal failure)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
