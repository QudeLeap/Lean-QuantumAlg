/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Size.Load
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Size.Terminal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Probability
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Restart.Size

/-! # Paid setup, verification, fresh retries and cleanup around the two window schedules -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve Sampling.Recovery

private def scopedOpeningSize (capacity scalarWidth windows : Nat) : Nat :=
  1216 * scalarWidth + 9060 * SmallOrder.Preparation.windowBaseCount scalarWidth +
    18 * capacity + 806 + windows + 1218 * (scalarWidth + 4) + 274

private def scopedPendingSize (capacity scalarWidth windows : Nat) : Nat :=
  reloadStaticEnvelope capacity scalarWidth (encoding capacity).width +
    windows + 1214 * (scalarWidth + 4) + 258

private def scopedTotalSize (capacity first later retry : Nat) : Nat :=
  3 + first + later * (retry + 3) + (6 + 8 * (encoding capacity).width)

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (reflection : WindowReflection capacity)
  (source : CInputRef base (Input.shape capacity scalarWidth))

private lemma first_attempt_static_size :
    let start := scopedFirstVerified base capacity scalarWidth empty params within odd nontrivial
      services reflection source
    let windows := scopedMeasuredWindows base capacity scalarWidth empty params within odd
      nontrivial services reflection
    start.size = scopedOpeningSize capacity scalarWidth windows.size := by
  intro start windows
  let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
  let prepare := Factory.Prepared.code base capacity scalarWidth rows empty services source
  let borrowed := originalPreparedRead base capacity scalarWidth empty source
  let step := scopedFirstStep base capacity scalarWidth empty params within odd nontrivial
    services reflection
  exact (opening_static_size prepare borrowed step).trans
    (congrArg (fun n => n + windows.size + 1218 * (scalarWidth + 4) + 274)
      (Factory.Prepared.code_size base capacity scalarWidth rows empty services source))

private lemma pending_attempt_static_size :
    let pending := scopedPaidRetry base capacity scalarWidth empty params within odd nontrivial
      services reflection source
    let windows := scopedLaterWindows base capacity scalarWidth empty params within odd nontrivial
      services reflection
    Nat.le pending.size (scopedPendingSize capacity scalarWidth windows.size) := by
  intro pending windows
  let load := retryLoad base capacity scalarWidth empty services source
  let borrowed := retryBorrowedInput base capacity scalarWidth empty source
  let step := scopedPaidStep base capacity scalarWidth empty params within odd nontrivial
    services reflection
  let results := retryResult base capacity scalarWidth empty
  let ports := retryVerification base capacity scalarWidth empty
  have loaded : load.size ≤ reloadStaticEnvelope capacity scalarWidth
      (RetryContext base capacity scalarWidth empty).systemCount :=
    retry_load_static_size base capacity scalarWidth empty services source
  have moved := loaded.trans_eq (congrArg (reloadStaticEnvelope capacity scalarWidth)
    (retry_system_count base capacity scalarWidth empty))
  exact (pending_static_size load borrowed step results ports).le.trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right moved windows.size)
      (1214 * (scalarWidth + 4))) 258)

private lemma empty_run_static_size :
    (emptyRetryRun services base scalarWidth).code.size = 1 := rfl

private lemma positive_run_static_size (later : Nat) :
    let run := scopedPositiveRetry base capacity scalarWidth empty params within odd nontrivial
      services reflection source later
    let first := scopedMeasuredWindows base capacity scalarWidth empty params within odd nontrivial
      services reflection
    let retry := scopedLaterWindows base capacity scalarWidth empty params within odd nontrivial
      services reflection
    let opening := scopedOpeningSize capacity scalarWidth first.size
    let next := scopedPendingSize capacity scalarWidth retry.size
    Nat.le run.code.size (scopedTotalSize capacity opening later next) := by
  intro run first retry opening next
  let start := scopedFirstVerified base capacity scalarWidth empty params within odd nontrivial
    services reflection source
  let pending := scopedPaidRetry base capacity scalarWidth empty params within odd nontrivial
    services reflection source
  have code := checked_run_static_size_le start pending (Factory.Prepared.layout capacity)
    (retryPhysicalWires base capacity scalarWidth empty)
    (retryResetResult base capacity scalarWidth empty)
    (retryVerification base capacity scalarWidth empty) later
  have prepared : start.size = opening :=
    first_attempt_static_size base capacity scalarWidth empty params within odd nontrivial
      services reflection source
  have paid : Nat.le pending.size next :=
    pending_attempt_static_size base capacity scalarWidth empty params within odd nontrivial
      services reflection source
  have guarded := Nat.add_le_add_right paid 3
  exact code.trans (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left prepared.le 3)
      (Nat.mul_le_mul_left later guarded)) _)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
