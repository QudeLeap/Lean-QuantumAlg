/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder
import all QuantumAlg.Core.Execution.Classical.Composition.Range
import all QuantumAlg.Core.Execution.Measurement.Cells

/-! # Retained measurements, checked decisions and retries for either arithmetic layout -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native
open QuantumFourierTransform.Semiclassical.Window Query.Sparse.Source

variable {base prepared live : RuntimeCtx .quantum}
  {capacity scalarWidth : Nat} {services : ClassicalOracleModel}

private abbrev retainedResults (prepared : RuntimeCtx .quantum) (scalarWidth : Nat) :=
  MeasurementCells.context prepared 2 (2 * (scalarWidth + 4) + 1)

private abbrev retainedAttempts (prepared : RuntimeCtx .quantum) (capacity scalarWidth : Nat) :=
  verificationContext (retainedResults prepared scalarWidth) capacity scalarWidth

/-- Both layouts reserve both outcome streams and one reset cell before the first window. -/
private def checkedOpening
    (prepare : Circuit (StoredWordInput.model services) base prepared)
    (input : CInputRef prepared (Input.shape capacity scalarWidth))
    (step : WindowIndex (scalarWidth + 4) →
      Circuit (StoredWordInput.model services) (retainedResults prepared scalarWidth)
        (retainedResults prepared scalarWidth)) :
    Circuit (StoredWordInput.model services) base
      (retainedAttempts prepared capacity scalarWidth) :=
  let count := 2 * (scalarWidth + 4) + 1
  let reserve := MeasurementCells.allocate (model := StoredWordInput.model services)
    prepared 2 count
  let windows := sequenceCode step (schedule (scalarWidth + 4))
  let verify := verifyRetainedOutcomes services (MeasurementCells.liftInput 2 input count)
    (retainedWindowResults prepared (scalarWidth + 4))
  (prepare.seq (reserve.seq windows)).seq verify

/-- Reload once, rerun exactly the same schedule and overwrite the same checked destinations. -/
private def checkedPending
    (reload : Circuit (StoredWordInput.model services) live live)
    (input : CInputRef live (Input.shape capacity scalarWidth))
    (step : WindowIndex (scalarWidth + 4) → Circuit (StoredWordInput.model services) live live)
    (results : BitPosition (scalarWidth + 4) → CWriteRef live (.finite 2))
    (ports : VerificationPorts live capacity scalarWidth) :
    Circuit (StoredWordInput.model services) live live :=
  let windows := sequenceCode step (schedule (scalarWidth + 4))
  let verify := Nearest.recoverAndVerifyStored (model := StoredWordInput.model services)
    input (pairedRecoveryInput results) ports.inverseSuccess ports.candidate
    ports.reconstruction ports.scalarResult ports.accepted
  reload.seq (windows.seq verify)

/-- The accepted flag guards only the fresh retry. Cleanup always measures the complete bank. -/
private def checkedPositive {count : Nat}
    (first : Circuit (StoredWordInput.model services) base live)
    (pending : Circuit (StoredWordInput.model services) live live)
    (physical : QubitLayout count)
    (same : physical.toQuantum.wires = live.quantumLayout.wires)
    (reset : CWriteRef live (.finite 2)) (ports : VerificationPorts live capacity scalarWidth)
    (later : Nat) :
    AlgorithmRun (StoredWordInput.model services) base (retryOutputContext live scalarWidth)
      (retryOutputShape scalarWidth) :=
  let accepted := CInputRef.storage ports.accepted.toCStorageRef
  let attempts := first.seq (Circuit.forRange later (fun _ =>
    .ifBit accepted (.id _) pending))
  let finish := (fullBankReset physical same reset services).seq (packCheckedOutput services ports)
  let result := retryOutputRef live scalarWidth
  ⟨attempts.seq finish, Output.all _ (.read (.storage result.toCStorageRef))⟩

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
