/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Reload.Protection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.ReadProtection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Key.IndexEquality

/-! # Actual repeated windows preserve every original paid operand row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery Window.Source
open ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
  (witness : Input.Witness capacity scalarWidth)
  (row : WindowIndex (scalarWidth + 4))

private def RetryScheduleKeepsPaidRow : Prop :=
  let windows := retryWindow base capacity scalarWidth empty params within odd nontrivial services
  CircuitReadSupport environment
    (observedRetryOperand base capacity scalarWidth empty params within odd nontrivial row)
    (RetryPaidOperandDomain capacity scalarWidth witness row)
    (sequenceCode windows (schedule (scalarWidth + 4)))

-- Schedule preservation specializes the paid-row law at dependent window indices.
private lemma retry_windows_keep_paid_operand (modulus : ModulusSpec capacity)
    (resetFree : (retryResetResult base capacity scalarWidth empty).key ∉
      observedRetryOperandKeys base capacity scalarWidth empty params within odd nontrivial row)
    (resultsFree : ∀ position, (retryResult base capacity scalarWidth empty position).key ∉
      observedRetryOperandKeys base capacity scalarWidth empty params within odd nontrivial row) :
    RetryScheduleKeepsPaidRow base capacity scalarWidth empty params within odd nontrivial
      environment witness row := by
  let observed := observedRetryOperand base capacity scalarWidth empty params within
    odd nontrivial row
  let valid := RetryPaidOperandDomain capacity scalarWidth witness row
  let window := retryWindow base capacity scalarWidth empty params within odd nontrivial services
  let step := retry_window_keeps_paid_operand base capacity scalarWidth empty params within
    odd nontrivial environment witness row modulus resetFree resultsFree
  exact sequence_keeps_borrowed_reads environment observed valid window step
    (Sampling.schedule (scalarWidth + 4))

-- The original schedule combines reload protection with its retained operand identity.
private lemma retry_original_schedule_keeps_paid_operand (modulus : ModulusSpec capacity) :
    RetryScheduleKeepsPaidRow base capacity scalarWidth empty params within odd nontrivial
      environment witness row := by
  let reload := retry_reload_protects_original_paid_rows base capacity scalarWidth empty params
    within odd nontrivial row
  let same := retry_operand_at_chronological_index base capacity scalarWidth empty params within
    odd nontrivial row
  let keepResult (outcome : BitPosition (Nat.add scalarWidth 4)) :=
    retry_operands_outcomes_free base capacity scalarWidth empty params within odd nontrivial
      (positionForWindowIndex row) outcome
  apply retry_windows_keep_paid_operand base capacity scalarWidth empty params within odd
    nontrivial environment witness row modulus reload.2
  intro outcome
  change (retryResult base capacity scalarWidth empty outcome).key ∉
    (retryPaidTableOperand base capacity scalarWidth empty params within odd nontrivial
      row).storageKeys
  rw [← same]
  exact keepResult outcome

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
