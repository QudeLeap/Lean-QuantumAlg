/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Core.Execution.Measurement.Cells
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Output.Transfer

/-! # Carry a solved small-order scalar through either physical allocation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve

variable {initial prepared : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (w scalarWidth : Nat)

/-- No data gates, retries or checks execute on this branch. The checked slots are empty. -/
private def checkedSmallTail
    (bank : Circuit (StoredWordInput.model services) initial prepared)
    (transport : ClassicalWorkspace.Transport initial prepared)
    (answer : CInputRef initial (retryOutputShape scalarWidth)) :
    Circuit (StoredWordInput.model services) initial
      (retryOutputContext (retainedAttempts prepared w scalarWidth) scalarWidth) :=
  let live := retainedAttempts prepared w scalarWidth
  let count := 2 * (scalarWidth + 4) + 1
  let retained := retainedResults prepared scalarWidth
  let reserve := MeasurementCells.allocate (model := StoredWordInput.model services)
    prepared 2 count
  let checks := RetainedCells.allocate (model := StoredWordInput.model services) retained
    (verificationShapes w scalarWidth)
  let final := retainRetryOutput services live scalarWidth
  let kept := MeasurementCells.liftInput 2 (transport.liftInput answer) count
  let saved := (verificationTransport retained w scalarWidth).liftInput kept
  let read := saved.underRetained live.canonicalFreshKey (retryOutputShape scalarWidth)
    live.canonicalFreshKey_fresh
  let out := retryOutputRef live scalarWidth
  let copy := SmallOrder.Output.transfer (model := StoredWordInput.model services) read out
  (((bank.seq reserve).seq checks).seq final).seq copy

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
