/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Rejected
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.BranchStoreSupport
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.PendingPrefix

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Prefix.Store

/-! # The actual conditional retry round preserves its accepted or reloaded paid prefix. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit Sampling ClassicalRoutines.EllipticCurve

noncomputable section

private lemma skip_when_accepted {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {R : Register} {History : Type} [Fintype History]
    (environment : model.Environment) (flag : CInputRef ctx .bit)
    (pending : Circuit model ctx ctx) (property : Store ctx → Prop)
    (rerun : ∀ (before : State ctx R (model.HiddenState × History)),
      SupportedStores before property →
        SupportedStores (pending.execute environment R before) property)
    (state : State ctx R (model.HiddenState × History))
    (kept : SupportedStores state property) :
    SupportedStores ((Circuit.ifBit flag (Circuit.id (model := model) ctx) pending).execute
      environment R state) property := by
  refine supported_stores_if_bit environment flag _ pending property ?_ rerun state kept
  intro before admitted returned live
  obtain ⟨store, hidden, history, ⟨⟩⟩ := returned
  rw [Circuit.execute_id_block] at live
  exact admitted (store, hidden, history) live

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  {services : ClassicalOracleModel} {Reference : Register}
  (input : CInputRef base (Input.shape capacity scalarWidth))
  (witness : Input.Witness capacity scalarWidth)

attribute [local irreducible] Circuit.execute Circuit.pathFintype

-- The later-round proof follows each supported branch of the original retry.
private lemma retry_actual_later_round_keeps_paid_prefix
    {History : Type} [historyFinite : Fintype History]
    (environment : (StoredWordInput.model services).Environment)
    (state : State (RetryContext base capacity scalarWidth empty) Reference
      (services.HiddenState × History))
    (before : PaidRetryPrefix base capacity scalarWidth empty params within odd nontrivial
      (services := services) (Reference := Reference) input witness state) :
    let round := sparseLaterRound base capacity scalarWidth empty params within odd
      nontrivial services input
    PaidRetryPrefix base capacity scalarWidth empty params within odd nontrivial
      (services := services) (Reference := Reference) input witness
      (round.execute environment Reference state) := by
  intro round
  let ctx := RetryContext base capacity scalarWidth empty
  let flag := retryAccepted base capacity scalarWidth empty
  let load := retryLoad base capacity scalarWidth empty services input
  let windows := sequenceCode
    (retryWindow base capacity scalarWidth empty params within odd nontrivial services)
    (schedule (Nat.add scalarWidth 4))
  let verify := retryVerify base capacity scalarWidth empty services input
  let pending := load.seq (windows.seq verify)
  let property := original_paid_prefix_store base capacity scalarWidth empty params within odd
    nontrivial input witness
  let support {H : Type} [Fintype H] (current : State ctx Reference
      (services.HiddenState × H)) :=
    original_paid_prefix_as_store_support base capacity scalarWidth empty params within odd
      nontrivial (services := services) input witness current
  have rerun (sliced : State ctx Reference (services.HiddenState × History))
      (admitted : SupportedStores sliced property) :
      SupportedStores (pending.execute environment Reference sliced) property :=
    (support (pending.execute environment Reference sliced)).mp
      (@retry_original_pending_arm_preserves_paid_prefix base capacity scalarWidth empty params
        within odd nontrivial services Reference input witness History historyFinite environment
        sliced ((support sliced).mpr admitted))
  exact (support (round.execute environment Reference state)).mpr
    (skip_when_accepted environment flag pending property rerun state
      ((support state).mp before))

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
