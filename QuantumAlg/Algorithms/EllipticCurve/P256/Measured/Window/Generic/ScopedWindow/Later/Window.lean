/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Program
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Record.Lift

/-! # The same physical scoped bank in a later retained P-256 window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Source Arithmetic.Point.Window.Query.Sparse.Sequence

noncomputable section

/-- Use the transported bank, signed table row and the same reflection at the original index. -/
private def p256ScopedLaterBank (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (index : Arithmetic.Point.Window.Sampling.WindowIndex 260) :
    Circuit (StoredWordInput.model services) (RetryContext base 256 256 empty)
      (RetryContext base 256 256 empty) :=
  scopedPaidBank base 256 256 empty SparseInstance.parameters
    p256_width p256_odd p256_nontrivial services p256ScopedReflection index

/-- Keep the same active reset and write the inverse results through the original retry ports. -/
private def p256ScopedLaterWindowAt (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (index : Arithmetic.Point.Window.Sampling.WindowIndex 260) :
    Circuit (StoredWordInput.model services) (RetryContext base 256 256 empty)
      (RetryContext base 256 256 empty) :=
  scopedPaidStep base 256 256 empty SparseInstance.parameters
    p256_width p256_odd p256_nontrivial services p256ScopedReflection index

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
