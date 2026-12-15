/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped.Law
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.LaterRoundPrefix
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Rows.Initial.Verified

/-! # The fixed sparse implementation preserves the original paid-prefix predicate -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit Sampling Sampling.Recovery Window.Source ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset

noncomputable section

attribute [local irreducible] Sampling.windowCount Circuit.execute Circuit.pathFintype Circuit.Path

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters) (within : Nat.le (Arithmetic.Sparse.width params) w)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  {services : ClassicalOracleModel} {R : Register}
  (environment : (StoredWordInput.model services).Environment)
  (input : CInputRef base (Input.shape w s))
  (witness : Input.Witness w s)

private lemma paid_prefix_of_same_store {pre : RuntimeCtx .quantum}
    {actual prior : Circuit (StoredWordInput.model services) pre (RetryContext base w s empty)}
    (same : Circuit.SameOutcomes (model := StoredWordInput.model services) environment
      (left := actual) (right := prior) (fun _ => ())
      (fun _ => ()))
    {H : Type} [Fintype H] (state : State pre R (Prod services.HiddenState H))
    (valid : PaidRetryPrefix base w s empty params within odd nontrivial
      (services := services) (Reference := R) input witness (prior.execute environment R state)) :
    PaidRetryPrefix base w s empty params within odd nontrivial
      (services := services) (Reference := R) input witness (actual.execute environment R state) :=
  ⟨same_store_read_support same state _ _ valid.1,
    fun i => same_store_read_support same state _ _ (valid.2 i)⟩

private lemma scoped_opening_paid_prefix
    {H : Type} [Fintype H] (state : State base R (Prod services.HiddenState H))
    (valid : PositiveReadDomain state input (Input.valid witness))
    (large : FirstWindowLargeOrder witness) :
    let first := scopedFirstVerified base w s empty params within odd nontrivial
      services (sparseReflection w params within) input
    PaidRetryPrefix base w s empty params within odd nontrivial
      (services := services) (Reference := R) input witness
        (first.execute environment R state) := by
  let same := scoped_opening_sameStore base w s empty params within odd nontrivial
    services input environment
  let ready := retry_original_first_verified_initializes_paid_prefix base w s empty params
    within odd nontrivial environment input witness state valid large
  exact paid_prefix_of_same_store base w s empty params within odd nontrivial environment
    input witness same state ready

private lemma scoped_later_paid_prefix
    {H : Type} [Fintype H] (state : State (RetryContext base w s empty) R
      (Prod services.HiddenState H))
    (valid : PaidRetryPrefix base w s empty params within odd nontrivial
      (services := services) (Reference := R) input witness state) :
    let next := scopedLaterRound base w s empty params within odd nontrivial
      services (sparseReflection w params within) input
    PaidRetryPrefix base w s empty params within odd nontrivial
      (services := services) (Reference := R) input witness (next.execute environment R state) := by
  let same := scoped_pending_sameStore base w s empty params within odd nontrivial
    services input environment
  let ready := retry_actual_later_round_keeps_paid_prefix base w s empty params within odd
    nontrivial input witness environment state valid
  exact paid_prefix_of_same_store base w s empty params within odd nontrivial environment
    input witness same state ready

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
