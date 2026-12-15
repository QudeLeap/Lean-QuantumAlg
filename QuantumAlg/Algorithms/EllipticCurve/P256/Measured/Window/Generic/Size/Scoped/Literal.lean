/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Run
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Size.Scoped.WindowLiteral
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Size.Run

/-! # The literal static bound of the actual three-attempt P-256 program -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Source
open Arithmetic.Point.Window.Sampling.Recovery (sequence_static_size_le)
open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime (retry_size_mono)

noncomputable section

variable (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
  (services : ClassicalOracleModel) (input : CInputRef base (Input.shape 256 256))

private def scheduleLimit : Nat := 1 + 34 + 34 * 108024934724

private lemma stored_schedule_le {ctx : RuntimeCtx .quantum}
    (window : Arithmetic.Point.Window.Sampling.WindowIndex 260 →
      Circuit (StoredWordInput.model services) ctx ctx)
    (each : ∀ i, (window i).size ≤ 108024934724) :
    (Arithmetic.Point.Window.Sampling.sequenceCode window
      (Arithmetic.Point.Window.Sampling.schedule 260)).size ≤ scheduleLimit := by
  let indices := Arithmetic.Point.Window.Sampling.schedule 260
  refine (sequence_static_size_le window (fun _ => 108024934724) each indices).trans ?_
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
  have count : indices.length = 34 := Arithmetic.Point.Window.Sampling.schedule_length 260
  rw [count]
  exact Nat.le_refl _

private lemma stored_retries_le :
    scopedTotalSize 256 (scopedOpeningSize 256 256 scheduleLimit) 2
      (scopedPendingSize 256 256 scheduleLimit) ≤ 11018545400688 := by
  unfold scopedTotalSize scopedPendingSize
  rw [commonBank_width]
  decide +kernel

private lemma p256_scoped_three_static_size_le :
    (p256ScopedRetryRun base empty services input 3).code.size ≤ 11018545400688 := by
  have first := stored_schedule_le services (p256ScopedWindowAt base empty services)
    (p256_scoped_first_window_static_le base empty services)
  have paid := stored_schedule_le services (p256ScopedLaterWindowAt base empty services)
    (p256_scoped_paid_window_static_le base empty services)
  have actual := positive_run_static_size base 256 256 empty SparseInstance.parameters p256_width
    p256_odd p256_nontrivial services p256ScopedReflection input 2
  exact Nat.le_trans actual
    ((retry_size_mono 256 256 2 _ _ scheduleLimit first paid).trans stored_retries_le)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
