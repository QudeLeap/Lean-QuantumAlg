/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Program
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame

/-! # The original retained verifier after the prepared scoped P-256 windows -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Source

noncomputable section

/-- Use the existing paid verifier on the same borrowed input and exact retained Fourier results. -/
private def p256ScopedFirstVerifier (base : RuntimeCtx .quantum)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape 256 256)) :
    Circuit (StoredWordInput.model services) (Retained base empty)
      (RetryContext base 256 256 empty) :=
  scopedFirstVerifier base 256 256 empty services input

/-- Run the first actual scoped chronology and its native checker in the ordinary retry context. -/
private def p256ScopedVerifiedFirstRound (base : RuntimeCtx .quantum)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape 256 256)) :
    Circuit (StoredWordInput.model services) base (RetryContext base 256 256 empty) :=
  scopedFirstVerified base 256 256 empty SparseInstance.parameters
    p256_width p256_odd p256_nontrivial services p256ScopedReflection input

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
