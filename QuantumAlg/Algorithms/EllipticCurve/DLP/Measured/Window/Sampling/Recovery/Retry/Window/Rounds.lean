/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped.Law
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped.Failure
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Window.Prefix
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Output.Original.Retry.Records

/-! # Success from the verified first round and all rejected prefixes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit Sampling.Recovery ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset

noncomputable section

attribute [local irreducible] Sampling.windowCount Circuit.execute

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters) (within : Nat.le (Arithmetic.Sparse.width params) w)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  {services : ClassicalOracleModel} {R : Register}
  (environment : (StoredWordInput.model services).Environment)
  (input : CInputRef base (Input.shape w s))
  (witness : Input.Witness w s)

private def VerifiedMass {pre live : RuntimeCtx .quantum} {H : Type} [Fintype H]
    (flag : CInputRef live .bit) (code : Circuit (StoredWordInput.model services) pre live)
    (state : State pre R (Prod services.HiddenState H)) (threshold : ℝ) : Prop :=
  state.mass * threshold ≤
    (Circuit.execute (model := StoredWordInput.model services)
      code environment R state).effectWeight
      (fun record => acceptedEffect (fun store => (store.read flag).toBool) true record.1)

private def VerifiedPaidRounds (threshold : ℝ) : Prop :=
  ∀ {H : Type} [Fintype H]
    (state : State (RetryContext base w s empty) R (Prod services.HiddenState H)),
    PaidRetryPrefix base w s empty params within odd nontrivial
      (services := services) (Reference := R) input witness state →
    VerifiedMass environment (retryAccepted base w s empty)
      (pendingAttempt base w s empty params within odd nontrivial (services := services) input)
      state threshold

private lemma scoped_pending_of_verified {threshold : ℝ}
    (pending : VerifiedPaidRounds base w s empty params within odd nontrivial
      (R := R) environment input witness threshold)
    {H : Type} [Fintype H]
    (before : State (RetryContext base w s empty) R (Prod services.HiddenState H))
    (ready : PaidRetryPrefix base w s empty params within odd nontrivial
      (services := services) (Reference := R) input witness before) :
    let flag := retryAccepted base w s empty
    let decision := fun store : Store (RetryContext base w s empty) => (store.read flag).toBool
    let later := scopedPaidRetry base w s empty params within odd nontrivial services
      (sparseReflection w params within) input
    supportedGain environment decision later threshold before := by
  intro flag decision later
  let rejected := before.selectClassical (fun original => decision original.1) false
  let kept := paid_retry_prefix_on_false base w s empty params within odd nontrivial
    input witness before ready
  let paid := paid_retry_sameStore base w s empty params within odd nontrivial services
    (sparseReflection w params within) input environment
  have equal := Circuit.SameOutcomes.effectWeight_store environment paid R rejected
    (fun store (_ : H) => acceptedEffect decision true store)
  exact (pending rejected kept).trans_eq equal.symm

private lemma verified_opening_gain {live : RuntimeCtx .quantum}
    (state : State base R (Prod services.HiddenState Unit))
    (threshold : ℝ) (flag : CInputRef live .bit)
    {prior actual : Circuit (StoredWordInput.model services) base live}
    (same : Circuit.SameOutcomes (model := StoredWordInput.model services) environment
      (left := actual) (right := prior) (fun _ => ())
      (fun _ => ()))
    (opening : VerifiedMass environment flag prior state threshold) :
    VerifiedMass environment flag actual state threshold := by
  let decision := fun store : Store live => (store.read flag).toBool
  let check := Circuit.SameOutcomes.effectWeight_store environment same R state
    (fun store (_ : Unit) => acceptedEffect decision true store)
  unfold VerifiedMass at opening
  exact opening.trans_eq check.symm

private def sparsePaidInvariant :
    PrefixInvariant (model := StoredWordInput.model services) (RetryContext base w s empty) R :=
  fun state => PaidRetryPrefix base w s empty params within odd nontrivial
    (services := services) (Reference := R) input witness state

private lemma sparse_scoped_conditions
    (entry : OracleInput services base R)
    (valid : PositiveReadDomain (State.skip entry.state) input (Input.valid witness))
    (large : FirstWindowLargeOrder witness)
    (threshold : ℝ)
    (opening : VerifiedMass environment (retryAccepted base w s empty)
      (sparseVerifiedFirstRound base w s empty params within odd nontrivial services input)
      (State.skip entry.state) threshold)
    (pending : VerifiedPaidRounds base w s empty params within odd nontrivial
      (R := R) environment input witness threshold) :
    ScopedRoundFloors base w s empty params within odd nontrivial (sparseReflection w params within)
      environment input entry threshold
      (sparsePaidInvariant base w s empty params within odd nontrivial input witness) := by
  constructor
  · exact scoped_opening_paid_prefix base w s empty params within odd nontrivial
      environment input witness (State.skip entry.state) valid large
  · intro H finite state ready
    exact scoped_later_paid_prefix base w s empty params within odd nontrivial
      environment input witness state ready
  · let first := scoped_opening_sameStore base w s empty params within odd nontrivial
      services input environment
    have bound := verified_opening_gain base environment (State.skip entry.state)
      threshold (retryAccepted base w s empty) first opening
    unfold VerifiedMass at bound
    rw [admitted_mass entry, one_mul] at bound
    exact bound
  · intro H finite state ready
    exact scoped_pending_of_verified base w s empty params within odd nontrivial
      environment input witness pending state ready

private def SparseNoneAtMost (entry : OracleInput services base R) (count : Nat) (threshold : ℝ) :
    Prop :=
  let run := scopedRetryRun base w s empty params within odd nontrivial services
    (sparseReflection w params within) input count
  run.outputDistribution environment entry .optionNone ≤
    ENNReal.ofReal (((1 : ℝ) - threshold) ^ count)

private lemma sparse_scoped_rounds
    (entry : OracleInput services base R)
    (valid : PositiveReadDomain (State.skip entry.state) input (Input.valid witness))
    (large : FirstWindowLargeOrder witness)
    (count : Nat) (threshold : ℝ) (bounded : threshold ≤ 1)
    (opening : VerifiedMass environment (retryAccepted base w s empty)
      (sparseVerifiedFirstRound base w s empty params within odd nontrivial services input)
      (State.skip entry.state) threshold)
    (pending : VerifiedPaidRounds base w s empty params within odd nontrivial
      (R := R) environment input witness threshold) :
    SparseNoneAtMost base w s empty params within odd nontrivial environment input
      entry count threshold := by
  let invariant : PrefixInvariant (model := StoredWordInput.model services)
      (RetryContext base w s empty) R :=
    sparsePaidInvariant base w s empty params within odd nontrivial input witness
  let proof := sparse_scoped_conditions base w s empty params within odd nontrivial
    environment input witness entry valid large threshold opening pending
  exact scoped_retry_failure_bound base w s empty params within odd nontrivial
    (sparseReflection w params within) environment input entry count threshold bounded
    invariant proof

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
