/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Later.Round
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.VerifiedFirstRound
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Execution.Classical.Composition.Range
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation

/-! # The original checked retry control with the common scoped P-256 windows -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Source
open QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling.Recovery

noncomputable section

/-- Retain the original accepted flag, terminal full-bank reset and paid optional output. -/
private def p256ScopedPositiveRetryRun (base : RuntimeCtx .quantum)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape 256 256)) (laterCount : Nat) :
    AlgorithmRun (StoredWordInput.model services) base
      (retryOutputContext (RetryContext base 256 256 empty) 256) (retryOutputShape 256) :=
  scopedPositiveRetry base 256 256 empty SparseInstance.parameters
    p256_width p256_odd p256_nontrivial services p256ScopedReflection input laterCount

/-- Zero retains the empty result, and each positive count uses the same prepared bank. -/
private def p256ScopedRetryRun (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (input : CInputRef base (Input.shape 256 256)) :
    (roundCount : Nat) → AlgorithmRun (StoredWordInput.model services) base
      (sparseRetryOutputContext base 256 256 empty roundCount) (retryOutputShape 256) :=
  scopedRetryRun base 256 256 empty SparseInstance.parameters
    p256_width p256_odd p256_nontrivial services p256ScopedReflection input

variable (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
  (services : ClassicalOracleModel)

private def scopedInitialPreparation (input : CInputRef base (Input.shape 256 256)) :=
  Arithmetic.Point.Window.Factory.Prepared.code base 256 256
    (SmallOrder.Preparation.windowBaseCount 256) empty services input

private def scopedRetainedAllocation :=
  MeasurementCells.allocate (model := StoredWordInput.model services)
    (chronologicalPreparedContext base 256 256 empty) 2 521

private def scopedTerminalReset :=
  fullBankReset (Arithmetic.Point.Window.Factory.Prepared.layout 256)
    (retryPhysicalWires base 256 256 empty) (retryResetResult base 256 256 empty) services

private def scopedTerminalPack :=
  packCheckedOutput services (retryVerification base 256 256 empty)

private def scopedTerminalCode :=
  (scopedTerminalReset base empty services).seq (scopedTerminalPack base empty services)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
