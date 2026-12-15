/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Program
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Run
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Schedule
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.MeasurementCount
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Scoped.Tally
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Scoped.Schedule
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Scoped.Readout
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics.Resources

/-! # A query lower bound coupled to the actual number of P-256 attempts -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve Circuit.PathMetric
open Arithmetic.Point.Window.Query.Sparse.Source
open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped

private def attemptCost {services : ClassicalOracleModel}
    {pre post : RuntimeCtx .quantum}
    (code : Circuit (StoredWordInput.model services) pre post) : Prop :=
  ∀ path, ∃ used ≤ 2, measurements code path = (used + 1) * 71526 ∧
    (used + 1) * 3435267972 ≤ classicalWork.charge code path

private lemma opening_reads : scheduleReads 256 256 = 70672 := by decide

private lemma paid_reads :
    scheduleReads 256 256 + (Arithmetic.Point.Window.encoding 256).width = 71526 :=
  congrArg₂ Nat.add opening_reads commonBank_width

private lemma full_query_floor : queryFloor 256 256 = 3435267972 := by decide

variable (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
  (services : ClassicalOracleModel) (input : CInputRef base (Input.shape 256 256))

/-- The expensive queries occur once plus exactly the paid retries. A short-circuited
attempt cannot be charged here merely because a further slot was available. -/
lemma scoped_measured_query_floor :
    attemptCost (p256ScopedRetryRun base empty services input 3).code :=
  AttemptCost.specialize
    (measured_attempts base 256 256 empty SparseInstance.parameters p256_width p256_odd
      p256_nontrivial services p256ScopedReflection input scopedMeasurementModulus 2)
    paid_reads full_query_floor

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
