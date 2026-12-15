/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Circuit
import all QuantumAlg.Core.Algorithm.AlgorithmRun.FixedOutput
import all QuantumAlg.Core.Execution.Borrowed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Zero

/-! # Physical zero on the shared P-256 bank after the terminal checked readout -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window

open Execution EncodedBit ClassicalRoutines.EllipticCurve PrimeFieldShortWeierstrass
open Arithmetic.P256.Point.Window.Sampling
open Arithmetic.Point.Window.Query.Sparse.Source
open Arithmetic.Point.Window.Sampling.Recovery

noncomputable section

private def endpointZeroSeed :
    endpointPost.quantumLayout.SelectedBasis endpointPost.borrowedSelectionᶜ :=
  endpointPost.quantumLayout.restrictSelectedBasis endpointPost.borrowedSelectionᶜ
    (zeroBank endpointPost)

private def endpointZeroRequirement : StateRequirement endpointPre endpointPost :=
  StateRequirement.marginal endpointPost.borrowedSelectionᶜ
    (.read (checkedOutputRead (ctx := RetryContext endpointPre 256 256 endpointEmpty)
      (scalarWidth := 256)))
    (fun _ _ => .pure (NormalizedVector.ket endpointZeroSeed))

private lemma endpoint_reinitializedAt (environment : endpointModel.Environment) :
    Circuit.ReinitializedAt endpointRun.code environment endpointZeroSeed := by
  let first := p256ScopedVerifiedFirstRound endpointPre endpointEmpty .empty endpointInput
  let later := Circuit.forRange 2 (fun _ =>
    p256ScopedLaterRound endpointPre endpointEmpty .empty endpointInput)
  let layout := Arithmetic.Point.Window.Factory.Prepared.layout 256
  let wires := retryPhysicalWires endpointPre 256 256 endpointEmpty
  let scratch := retryResetResult endpointPre 256 256 endpointEmpty
  let ports := retryVerification endpointPre 256 256 endpointEmpty
  let cleanup := (fullBankReset layout wires scratch .empty).seq (packCheckedOutput .empty ports)
  have owned := (Circuit.borrowedQuantumWires_preserved endpointRun.code).trans
    endpoint_noBorrowedQuantum
  exact Circuit.RestartCleanup.afterAt (first.seq later) cleanup environment endpointZeroSeed
    (checkedCleanup_reinitializedAt layout wires scratch ports environment owned)

/-- Every actual result, including failure, has the zero state on the retained owned bank. -/
lemma endpoint_zero_requirement (environment : endpointModel.Environment)
    {Reference : Register} (supplied : OracleInput .empty endpointPre Reference) :
    endpointZeroRequirement.Holds supplied.caller
      (endpointRun.finalState environment Reference supplied.state) :=
  AlgorithmRun.stateRequirement_of_reinitializedAt endpointRun environment endpointZeroSeed
    (endpoint_reinitializedAt environment) _ supplied

end

end QuantumAlg.EllipticCurve.P256.Measured.Window
