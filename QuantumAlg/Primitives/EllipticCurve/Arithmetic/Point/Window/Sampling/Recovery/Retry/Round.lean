/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame

/-! # Actual later sparse rounds reuse the original allocated bank and verifier destinations -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native
open QuantumFourierTransform.Semiclassical.Window
open Sampling.Recovery

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = [])
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params) (services : ClassicalOracleModel)

private abbrev Current := RetryContext base capacity scalarWidth empty

private def retryWindowData (index : Sampling.WindowIndex (scalarWidth + 4)) :=
  let data := chronologicalBankProgramData base capacity scalarWidth empty params within odd
    nontrivial index
  let resident := retainWindowBankData data (scalarWidth + 4)
  let bank := retryOwnedBank base capacity scalarWidth empty
  actualWindowBankTransportData resident (retryTransport base capacity scalarWidth empty)
    (retryContext_wires base capacity scalarWidth empty) bank
    ((retryOwnedBank_layout base capacity scalarWidth empty).trans
      (retryPhysicalWires base capacity scalarWidth empty))

private def retryWindowPorts (index : Sampling.WindowIndex (scalarWidth + 4)) :
    Ports (Current base capacity scalarWidth empty) (scalarWidth + 4)
      (index.queryHighRemaining capacity + index.queryLowWidth capacity + 1) :=
  let data := retryWindowData base capacity scalarWidth empty params within odd nontrivial index
  { stream := index.stream
    start := index.start
    within := chronological_window_within index capacity
    wires := ⟨commonWindowWire data, commonWindowWire_injective data⟩
    qubits := commonWindowWire_qubit data
    results := retryResult base capacity scalarWidth empty
    results_injective := retryResults_distinct base capacity scalarWidth empty }

private def retryWindow (index : Sampling.WindowIndex (scalarWidth + 4)) :
    Circuit (Call.Control.model services) (Current base capacity scalarWidth empty)
      (Current base capacity scalarWidth empty) :=
  let data := retryWindowData base capacity scalarWidth empty params within odd nontrivial index
  let ports := retryWindowPorts base capacity scalarWidth empty params within odd nontrivial index
  (actualWindowResetCode ports (retryResetResult base capacity scalarWidth empty) services).seq
    ((data.commonCode services).seq (liftedInverse ports))

private def retryLoad (input : CInputRef base (Input.shape capacity scalarWidth)) :
    Circuit (Call.Control.model services) (Current base capacity scalarWidth empty)
      (Current base capacity scalarWidth empty) :=
  let bank := retryOwnedBank base capacity scalarWidth empty
  let physical := Factory.Prepared.layout capacity
  let bankEq := (retryOwnedBank_layout base capacity scalarWidth empty).symm
  let correspondence := positionsOfEqualWires physical.toQuantum bank.layout bankEq
  let positions : Fin (capacity + capacity) ↪ Fin bank.count :=
    ⟨fun index => correspondence ((Initialization.word capacity).bit index).wire,
      correspondence.injective.comp (Initialization.word_distinct capacity)⟩
  restartSameBank bank physical (retryPhysicalWires base capacity scalarWidth empty) positions
    (fun index => (wireAtCorrespondingPosition _ _ bankEq
      ((Initialization.word capacity).bit index).wire).symm)
    (retryBorrowedInput base capacity scalarWidth empty input)
    (retryRawWrite base capacity scalarWidth empty)
    (retryResetResult base capacity scalarWidth empty) services

private def retryVerify (input : CInputRef base (Input.shape capacity scalarWidth)) :
    Circuit (Call.Control.model services) (Current base capacity scalarWidth empty)
      (Current base capacity scalarWidth empty) :=
  let ports := retryVerification base capacity scalarWidth empty
  Nearest.recoverAndVerifyStored (model := Call.Control.model services)
    (retryBorrowedInput base capacity scalarWidth empty input)
    (Sampling.pairedRecoveryInput (retryResult base capacity scalarWidth empty))
    ports.inverseSuccess ports.candidate ports.reconstruction ports.scalarResult ports.accepted

private def retryAccepted : CInputRef (Current base capacity scalarWidth empty) .bit :=
  .storage (retryVerification base capacity scalarWidth empty).accepted.toCStorageRef

/-- Only the still-unaccepted branch consumes a fresh draw and repeats the paid chronology. -/
private def sparseLaterRound (input : CInputRef base (Input.shape capacity scalarWidth)) :
    Circuit (Call.Control.model services) (Current base capacity scalarWidth empty)
      (Current base capacity scalarWidth empty) :=
  let windows := Sampling.sequenceCode
    (retryWindow base capacity scalarWidth empty params within odd nontrivial services)
    (Sampling.schedule (scalarWidth + 4))
  .ifBit (model := Call.Control.model services)
    (retryAccepted base capacity scalarWidth empty) (.id _)
    ((retryLoad base capacity scalarWidth empty services input).seq
      (windows.seq (retryVerify base capacity scalarWidth empty services input)))

/-- The initial accepted bit, actual charge and all subsequent rounds share the same fixed bank. -/
private def sparseVerifiedRetries (input : CInputRef base (Input.shape capacity scalarWidth))
    (laterCount : Nat) :
    Circuit (Call.Control.model services) base (Current base capacity scalarWidth empty) :=
  (sparseVerifiedFirstRound base capacity scalarWidth empty params within odd nontrivial
    services input).seq
    (Circuit.forRange laterCount (fun _ =>
      sparseLaterRound base capacity scalarWidth empty params within odd nontrivial services input))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
