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

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Prefix.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.LoadPrefix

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

variable {History : Type} [historyFinite : Fintype History]
  (environment : (StoredWordInput.model services).Environment)
  (failed : State (RetryContext base capacity scalarWidth empty) Reference
    (services.HiddenState × History))

-- The pending arm composes the original load, windows and verifier records.
private lemma retry_original_pending_arm_preserves_paid_prefix
    (before : PaidRetryPrefix base capacity scalarWidth empty params within odd nontrivial
      (services := services) (Reference := Reference) input witness failed) :
    let load := retryLoad base capacity scalarWidth empty services input
    let windows := sequenceCode
      (retryWindow base capacity scalarWidth empty params within odd nontrivial services)
      (schedule (Nat.add scalarWidth 4))
    let verify := retryVerify base capacity scalarWidth empty services input
    PaidRetryPrefix base capacity scalarWidth empty params within odd nontrivial
      (services := services) (Reference := Reference) input witness
      ((load.seq (windows.seq verify)).execute environment Reference failed) := by
  intro load windows verify
  let loaded := load.execute environment Reference failed
  let measured := windows.execute environment Reference loaded
  let loadedPrefix := @retry_original_load_preserves_paid_prefix base capacity scalarWidth
    empty params within odd nontrivial services Reference input witness History historyFinite
    environment failed before
  have measuredPrefix : PaidRetryPrefix base capacity scalarWidth empty params within odd
      nontrivial (services := services) (Reference := Reference) input witness measured :=
    retry_original_schedule_preserves_paid_prefix base capacity scalarWidth empty params within
      odd nontrivial environment input witness loaded loadedPrefix
  have verified := retry_verify_preserves_original_paid_prefix base capacity scalarWidth empty
    environment input witness measured params within odd nontrivial measuredPrefix
  let completed := original_paid_prefix_after_two base capacity scalarWidth empty params
    within odd nontrivial (services := services) (Reference := Reference) input witness
    environment windows verify loaded verified
  exact original_paid_prefix_after_two base capacity scalarWidth empty params within odd
    nontrivial (services := services) (Reference := Reference) input witness
    environment load (windows.seq verify) failed completed

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
