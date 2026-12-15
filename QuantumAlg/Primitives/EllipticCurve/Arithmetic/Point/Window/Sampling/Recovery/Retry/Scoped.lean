/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Execution.Classical.Composition.Range
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Record.Lift

/-! # Checked retries with the same paid offset, fixed queries, and retained bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace Window.Query.Sparse.Source

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling.Recovery Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (reflection : WindowReflection capacity)
  (input : CInputRef base (Input.shape capacity scalarWidth))

private abbrev RetryBank := RetryContext base capacity scalarWidth empty

private abbrev FirstBank := chronologicalRetainedContext base capacity scalarWidth empty

/-- Each chronological cut uses the caller's sparse parameters and placed reflection. -/
private def scopedFirstStep (index : Sampling.WindowIndex (scalarWidth + 4)) :
    Circuit (StoredWordInput.model services) (FirstBank base capacity scalarWidth empty)
      (FirstBank base capacity scalarWidth empty) :=
  let data := chronologicalBankProgramData base capacity scalarWidth empty params within odd
    nontrivial index
  let fits := chronological_window_within index capacity
  let ports := retainedWindowPorts data (scalarWidth + 4) index.start fits
  let reset := retainedWindowReset data (scalarWidth + 4) index.start fits services
  let bank := retainWindowBankData data (scalarWidth + 4)
  reset.seq ((bank.bankWithScopedQueries services reflection).seq (liftedInverse ports))

private def scopedMeasuredWindows :
    Circuit (StoredWordInput.model services) (FirstBank base capacity scalarWidth empty)
      (FirstBank base capacity scalarWidth empty) :=
  Sampling.sequenceCode (scopedFirstStep base capacity scalarWidth empty params within odd
    nontrivial services reflection) (Sampling.schedule (scalarWidth + 4))

/-- All real results and the reset slot are retained once on entry. -/
private def scopedMeasuredContinuation :
    Circuit (StoredWordInput.model services) (chronologicalPreparedContext base capacity
      scalarWidth empty) (FirstBank base capacity scalarWidth empty) :=
  (reserveWindowResults base capacity scalarWidth empty services).seq
    (scopedMeasuredWindows base capacity scalarWidth empty params within odd nontrivial
      services reflection)

private def scopedPreparedWindows :
    Circuit (StoredWordInput.model services) base (FirstBank base capacity scalarWidth empty) :=
  (Factory.Prepared.code base capacity scalarWidth
    (SmallOrder.Preparation.windowBaseCount scalarWidth) empty services input).seq
    (scopedMeasuredContinuation base capacity scalarWidth empty params within odd nontrivial
      services reflection)

private def scopedFirstVerifier :
    Circuit (StoredWordInput.model services) (FirstBank base capacity scalarWidth empty)
      (RetryBank base capacity scalarWidth empty) :=
  Sampling.verifyRetainedOutcomes services
    (originalRetainedRead base capacity scalarWidth empty input)
    (roundResults base capacity scalarWidth empty)

/-- The same checked recovery is used at every admissible capacity. -/
def scopedFirstVerified :
    Circuit (StoredWordInput.model services) base (RetryBank base capacity scalarWidth empty) :=
  checkedOpening
    (Factory.Prepared.code base capacity scalarWidth
      (SmallOrder.Preparation.windowBaseCount scalarWidth) empty services input)
    (originalPreparedRead base capacity scalarWidth empty input)
    (scopedFirstStep base capacity scalarWidth empty params within odd nontrivial services
      reflection)

private def scopedPaidBank (index : Sampling.WindowIndex (scalarWidth + 4)) :
    Circuit (StoredWordInput.model services) (RetryBank base capacity scalarWidth empty)
      (RetryBank base capacity scalarWidth empty) :=
  let bank := retryWindowData base capacity scalarWidth empty params within odd nontrivial index
  bank.bankWithScopedQueries services reflection

private def scopedPaidStep (index : Sampling.WindowIndex (scalarWidth + 4)) :
    Circuit (StoredWordInput.model services) (RetryBank base capacity scalarWidth empty)
      (RetryBank base capacity scalarWidth empty) :=
  let ports := retryWindowPorts base capacity scalarWidth empty params within odd nontrivial index
  let bank := scopedPaidBank base capacity scalarWidth empty params within odd nontrivial services
    reflection index
  (actualWindowResetCode ports (retryResetResult base capacity scalarWidth empty) services).seq
    (bank.seq (liftedInverse ports))

private def scopedLaterWindows :
    Circuit (StoredWordInput.model services) (RetryBank base capacity scalarWidth empty)
      (RetryBank base capacity scalarWidth empty) :=
  Sampling.sequenceCode (scopedPaidStep base capacity scalarWidth empty params within odd
    nontrivial services reflection) (Sampling.schedule (scalarWidth + 4))

/-- A pending attempt purchases a fresh offset and checks its result on the retained bank. -/
def scopedPaidRetry :
    Circuit (StoredWordInput.model services) (RetryBank base capacity scalarWidth empty)
      (RetryBank base capacity scalarWidth empty) :=
  checkedPending
    (retryLoad base capacity scalarWidth empty services input)
    (retryBorrowedInput base capacity scalarWidth empty input)
    (scopedPaidStep base capacity scalarWidth empty params within odd nontrivial services
      reflection)
    (retryResult base capacity scalarWidth empty)
    (retryVerification base capacity scalarWidth empty)

private def scopedLaterRound :
    Circuit (StoredWordInput.model services) (RetryBank base capacity scalarWidth empty)
      (RetryBank base capacity scalarWidth empty) :=
  .ifBit (retryAccepted base capacity scalarWidth empty) (.id _)
    (scopedPaidRetry base capacity scalarWidth empty params within odd nontrivial services
      reflection input)

private def scopedPositiveRetry (laterCount : Nat) :
    AlgorithmRun (StoredWordInput.model services) base
      (retryOutputContext (RetryBank base capacity scalarWidth empty) scalarWidth)
      (retryOutputShape scalarWidth) :=
  checkedPositive
    (scopedFirstVerified base capacity scalarWidth empty params within odd nontrivial services
      reflection input)
    (scopedPaidRetry base capacity scalarWidth empty params within odd nontrivial services
      reflection input)
    (Factory.Prepared.layout capacity)
    (retryPhysicalWires base capacity scalarWidth empty)
    (retryResetResult base capacity scalarWidth empty)
    (retryVerification base capacity scalarWidth empty) laterCount

/-- Zero rounds retain the empty result. Positive rounds use the same bank through cleanup. -/
def scopedRetryRun : (count : Nat) → AlgorithmRun (StoredWordInput.model services) base
    (sparseRetryOutputContext base capacity scalarWidth empty count) (retryOutputShape scalarWidth)
  | 0 => emptyRetryRun services base scalarWidth
  | laterCount + 1 => scopedPositiveRetry base capacity scalarWidth empty params within odd
    nontrivial services reflection input laterCount

end

end Window.Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
