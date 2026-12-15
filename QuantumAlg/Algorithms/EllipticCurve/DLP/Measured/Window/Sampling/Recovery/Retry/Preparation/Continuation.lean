/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.RetryPlacement
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Preparation.Continuation.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Weighted
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Loaded
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Factory.Prepared.RoundBound
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Sampling.Failure
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.CalibratedMass
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation

/-! # A recordwise Born bound lifts to the same-bank restarted mass -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native
open Query.Sparse.Source Query.Sparse.Source.PreparedReset

section Bank

variable {ctx post : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {R : Register} {H : Type} [Fintype H] {w scalarWidth : Nat}
  (environment : (StoredWordInput.model services).Environment)
  (bank : OwnedBank ctx) (physical : QubitLayout (encoding w).width)
  (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (positions : Fin (w + w) ↪ Fin bank.count)
  (placement : ∀ index,
    physical.toQuantum.wire ((Initialization.word w).bit index).wire =
      bank.layout.wire (positions index))
  (input : CInputRef ctx (Input.shape w scalarWidth))
  (raw : CWriteRef ctx (PointEquality.RawPointShape w)) (scratch : CWriteRef ctx (.finite 2))
  (witness : Input.Witness w scalarWidth)
  (state : State ctx R (services.HiddenState × H))
  (continuation : Circuit (StoredWordInput.model services) ctx post)
  (observed : Store post → Effect (post.register.prod R))

private abbrev loadedRetryPayoff (store : Store ctx) : ℝ :=
  Factory.Prepared.calibratedPayoff witness (store.read (.storage raw.toCStorageRef))

private def RestartBornBound : Prop :=
  let restart := restartSameBank bank physical same positions placement input raw scratch services
  let prepared := restart.execute environment R state
  Factory.Prepared.BasisContinuationBound continuation environment prepared observed
    (expectedRestartBasis physical same raw) (loadedRetryPayoff raw witness)

private def same_bank_calibrated_continuation
    (valid : ReadSupport state input (Input.valid witness))
    {threshold : ℝ} (lower : threshold ≤ Factory.Prepared.calibratedPaidMean witness) :=
  let restart := restartSameBank bank physical same positions placement input raw scratch services
  let basis := expectedRestartBasis physical same raw
  let payoff := loadedRetryPayoff raw witness
  let support := restartSameBank_loaded_diagonal bank physical same positions placement input
    raw scratch environment state
  let floor := restart_calibrated_record_mass environment bank physical same
    positions placement input raw scratch witness state valid lower
  let bound := loaded_continuation_of_record_bounds environment state restart continuation
    observed basis payoff support floor
  fun ready => PLift.up (bound ready)

end Bank

private def restart_calibrated_continuation_apply
    (base : RuntimeCtx .quantum) (w scalarWidth : Nat) (empty : base.quantumWires = [])
    {post : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {R : Register} {H : Type} [Fintype H]
    (environment : (StoredWordInput.model services).Environment)
    (source : CInputRef base (Input.shape w scalarWidth)) (witness : Input.Witness w scalarWidth)
    (state : State (RetryContext base w scalarWidth empty) R (services.HiddenState × H))
    (continuation : Circuit (StoredWordInput.model services)
      (RetryContext base w scalarWidth empty) post)
    (observed : Store post → Effect (post.register.prod R))
    (valid : ReadSupport state (retryBorrowedInput base w scalarWidth empty source)
      (Input.valid witness))
    {threshold : ℝ} (lower : threshold ≤ Factory.Prepared.calibratedPaidMean witness) :=
  let bank := retryOwnedBank base w scalarWidth empty
  let physical := Factory.Prepared.layout w
  let same := retryPhysicalWires base w scalarWidth empty
  let placed := actual_retry_offset_placement base w scalarWidth empty
  let input := retryBorrowedInput base w scalarWidth empty source
  let raw := retryRawWrite base w scalarWidth empty
  let scratch := retryResetResult base w scalarWidth empty
  @same_bank_calibrated_continuation (RetryContext base w scalarWidth empty) post services R
    H _ w scalarWidth environment bank physical same placed.1 placed.2.down input raw scratch
    witness state continuation observed valid threshold lower

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
