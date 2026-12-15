/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Rejected
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Schedule

import all QuantumAlg.Core.Execution.State.Support
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Reload.Paid
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.ScheduledPrefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.VerifiedPrefix

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.Load

import all QuantumAlg.Core.Execution.Circuit.Support.Sequence

/-! # The original loaded, measured, and verified pending arm retains its whole paid prefix. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit Sampling ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  {services : ClassicalOracleModel} {Reference : Register}
  (input : CInputRef base (Input.shape capacity scalarWidth))
  (witness : Input.Witness capacity scalarWidth)

attribute [local irreducible] PaidRetryPrefix

-- The composition transports support through both dependent execution paths.
private lemma original_paid_prefix_after_two
    {H : Type} [Fintype H] (environment : (StoredWordInput.model services).Environment)
    (first last : Circuit (StoredWordInput.model services)
      (RetryContext base capacity scalarWidth empty) (RetryContext base capacity scalarWidth empty))
    (state : State (RetryContext base capacity scalarWidth empty) Reference
      (services.HiddenState × H))
    (after : PaidRetryPrefix base capacity scalarWidth empty params within odd nontrivial
      (services := services) (Reference := Reference) input witness
      (last.execute environment Reference (first.execute environment Reference state))) :
    PaidRetryPrefix base capacity scalarWidth empty params within odd nontrivial
      (services := services) (Reference := Reference) input witness
      ((first.seq last).execute environment Reference state) := by
  unfold PaidRetryPrefix at after ⊢
  let borrowed := retryBorrowedInput base capacity scalarWidth empty input
  refine ⟨Circuit.supported_store_seq environment first last Reference state
    (fun store => Input.valid witness (store.read borrowed)) after.1, ?_⟩
  intro row
  let read := retryPaidTableOperand base capacity scalarWidth empty params within odd
    nontrivial row
  let valid := RetryPaidOperandDomain capacity scalarWidth witness row
  exact Circuit.supported_store_seq environment first last Reference state
    (fun store => valid (store.read read)) (after.2 row)

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
