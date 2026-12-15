/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Later.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence

/-! # The paid later P-256 attempt over the same 34 scoped windows -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Source

noncomputable section

/-- Execute the same two 260-bit streams in their actual chronological order. -/
private def p256ScopedLaterWindows (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) :
    Circuit (StoredWordInput.model services) (RetryContext base 256 256 empty)
      (RetryContext base 256 256 empty) :=
  scopedLaterWindows base 256 256 empty SparseInstance.parameters
    p256_width p256_odd p256_nontrivial services p256ScopedReflection

/-- Reload the original bank from the borrowed input, run the windows and verify their results. -/
private def p256ScopedPaidRetry (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (input : CInputRef base (Input.shape 256 256)) :
    Circuit (StoredWordInput.model services) (RetryContext base 256 256 empty)
      (RetryContext base 256 256 empty) :=
  scopedPaidRetry base 256 256 empty SparseInstance.parameters
    p256_width p256_odd p256_nontrivial services p256ScopedReflection input

/-- The original accepted cell short-circuits the same paid pending branch. -/
private def p256ScopedLaterRound (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (input : CInputRef base (Input.shape 256 256)) :
    Circuit (StoredWordInput.model services) (RetryContext base 256 256 empty)
      (RetryContext base 256 256 empty) :=
  scopedLaterRound base 256 256 empty SparseInstance.parameters
    p256_width p256_odd p256_nontrivial services p256ScopedReflection input

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
