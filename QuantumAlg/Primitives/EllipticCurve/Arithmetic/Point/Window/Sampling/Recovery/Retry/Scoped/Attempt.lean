/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Reflection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.State
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence.Comparison
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence
import all QuantumAlg.Core.Execution.Instrument.Comparison.Range
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Record.Lift

/-! # The scoped queries preserve each measured attempt for every window schedule -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling Sampling.Recovery

open QuantumFourierTransform.Semiclassical.Window

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel)
  (reflection : WindowReflection capacity)
  (source : CInputRef base (Input.shape capacity scalarWidth))

private abbrev reflectedLive := RetryContext base capacity scalarWidth empty

private abbrev reflectedFirstStep :=
  chronological_window_with_reflection base capacity scalarWidth empty params within odd
    nontrivial services reflection

private def reflectedFirstVerified :
    Circuit (StoredWordInput.model services) base (reflectedLive base capacity scalarWidth empty) :=
  let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
  let prepare := Factory.Prepared.code base capacity scalarWidth rows empty services source
  let reserve := reserveWindowResults base capacity scalarWidth empty services
  let step := reflectedFirstStep base capacity scalarWidth empty params within odd nontrivial
    services reflection
  let windows := sequenceCode step (schedule (scalarWidth + 4))
  (prepare.seq (reserve.seq windows)).seq
    (verifyRetainedOutcomes services (originalRetainedRead base capacity scalarWidth empty source)
      (roundResults base capacity scalarWidth empty))

private def reflectedPaidStep (index : WindowIndex (scalarWidth + 4)) :
    Circuit (StoredWordInput.model services) (reflectedLive base capacity scalarWidth empty)
      (reflectedLive base capacity scalarWidth empty) :=
  let data := retryWindowData base capacity scalarWidth empty params within odd nontrivial index
  let ports := retryWindowPorts base capacity scalarWidth empty params within odd nontrivial index
  (actualWindowResetCode ports (retryResetResult base capacity scalarWidth empty) services).seq
    ((data.common_bank_with_reflection services reflection).seq (liftedInverse ports))

private def reflectedPaidRetry :
    Circuit (StoredWordInput.model services) (reflectedLive base capacity scalarWidth empty)
      (reflectedLive base capacity scalarWidth empty) :=
  let step := reflectedPaidStep base capacity scalarWidth empty params within odd nontrivial
    services reflection
  let windows := sequenceCode step (schedule (scalarWidth + 4))
  (retryLoad base capacity scalarWidth empty services source).seq
    (windows.seq (retryVerify base capacity scalarWidth empty services source))

variable (environment : (StoredWordInput.model services).Environment)

private abbrev sameAttemptStore {before after : RuntimeCtx .quantum}
    (first second : Circuit (StoredWordInput.model services) before after) :=
  Circuit.SameOutcomes environment (left := first) (right := second) (fun _ => ()) (fun _ => ())

private lemma first_steps_sameStore (index : WindowIndex (scalarWidth + 4)) :
    sameAttemptStore services environment
      (scopedFirstStep base capacity scalarWidth empty params within odd nontrivial
        services reflection index)
      (reflectedFirstStep base capacity scalarWidth empty params within odd nontrivial
        services reflection index) := by
  let data := chronologicalBankProgramData base capacity scalarWidth empty params within odd
    nontrivial index
  let bound := chronological_window_within index capacity
  have bank := (retainWindowBankData data (scalarWidth + 4)).bankWithScopedQueries_sameStore
    services reflection environment
  exact Circuit.SameOutcomes.seqStore environment
    (Circuit.SameOutcomes.reflStore environment
      (retainedWindowReset data (scalarWidth + 4) index.start bound services))
    (Circuit.SameOutcomes.seqStore environment bank
      (Circuit.SameOutcomes.reflStore environment
        (liftedInverse (retainedWindowPorts data (scalarWidth + 4) index.start bound))))

private lemma paid_steps_sameStore (index : WindowIndex (scalarWidth + 4)) :
    sameAttemptStore services environment
      (scopedPaidStep base capacity scalarWidth empty params within odd nontrivial
        services reflection index)
      (reflectedPaidStep base capacity scalarWidth empty params within odd nontrivial
        services reflection index) := by
  let data := retryWindowData base capacity scalarWidth empty params within odd nontrivial index
  let ports := retryWindowPorts base capacity scalarWidth empty params within odd nontrivial index
  have middle := data.bankWithScopedQueries_sameStore services reflection environment
  exact Circuit.SameOutcomes.seqStore environment
    (Circuit.SameOutcomes.reflStore environment (actualWindowResetCode ports
      (retryResetResult base capacity scalarWidth empty) services))
    (Circuit.SameOutcomes.seqStore environment middle
      (Circuit.SameOutcomes.reflStore environment (liftedInverse ports)))

private lemma first_verified_sameStore :
    sameAttemptStore services environment
      (scopedFirstVerified base capacity scalarWidth empty params within odd nontrivial
        services reflection source)
      (reflectedFirstVerified base capacity scalarWidth empty params within odd nontrivial
        services reflection source) := by
  have windows := sequenceCode_sameStore environment
    (scopedFirstStep base capacity scalarWidth empty params within odd nontrivial
      services reflection)
    (reflectedFirstStep base capacity scalarWidth empty params within odd nontrivial
      services reflection)
    (first_steps_sameStore base capacity scalarWidth empty params within odd nontrivial
      services reflection environment) (schedule (scalarWidth + 4))
  let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
  exact Circuit.SameOutcomes.seqStore environment
    (Circuit.SameOutcomes.seqStore environment
      (Circuit.SameOutcomes.reflStore environment
        (Factory.Prepared.code base capacity scalarWidth rows empty services source))
      (Circuit.SameOutcomes.seqStore environment
        (Circuit.SameOutcomes.reflStore environment
          (reserveWindowResults base capacity scalarWidth empty services)) windows))
    (Circuit.SameOutcomes.reflStore environment
      (verifyRetainedOutcomes services (originalRetainedRead base capacity scalarWidth empty source)
        (roundResults base capacity scalarWidth empty)))

private lemma paid_retry_sameStore :
    sameAttemptStore services environment
      (scopedPaidRetry base capacity scalarWidth empty params within odd nontrivial
        services reflection source)
      (reflectedPaidRetry base capacity scalarWidth empty params within odd nontrivial
        services reflection source) := by
  have windows := sequenceCode_sameStore environment
    (scopedPaidStep base capacity scalarWidth empty params within odd nontrivial
      services reflection)
    (reflectedPaidStep base capacity scalarWidth empty params within odd nontrivial
      services reflection)
    (paid_steps_sameStore base capacity scalarWidth empty params within odd nontrivial
      services reflection environment) (schedule (scalarWidth + 4))
  exact Circuit.SameOutcomes.seqStore environment
    (Circuit.SameOutcomes.reflStore environment (retryLoad base capacity scalarWidth empty
      services source))
    (Circuit.SameOutcomes.seqStore environment windows
      (Circuit.SameOutcomes.reflStore environment
        (retryVerify base capacity scalarWidth empty services source)))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
