/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Program
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Schedule.Classical
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Run
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Scoped.Work
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Storage
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Frames
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Windows
import all QuantumAlg.Core.Execution.Trace.Resident
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.Space

/-! # P-256 residency from the same measured path used for the work bound -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Sequence.BankScopeProgramData
open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical

attribute [local irreducible] Circuit.peakResidentSpace RuntimeCtx.residentSpace

private lemma preparation_bits :
    SmallOrder.Preparation.additionalSpace .quantum 256 256 16 .classicalBits = 25902 :=
  (Storage.preparation_eq 256 256).trans (by decide +kernel)

private lemma measured_bits :
    measuredBits 256 256 (windowBits 256) ≤ 83911997 :=
  (Storage.measured_eq 256 256).trans_le (by decide +kernel)

variable (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
  (services : ClassicalOracleModel) (input : CInputRef base (Input.shape 256 256))

/-- The table scratch is shared and the retained verifier survives both later attempts. -/
lemma scoped_three_round_peak :
    (p256ScopedRetryRun base empty services input 3).code.ClassicalBound
      (83911997 + base.residentSpace .classicalBits) :=
  QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped.classical_peak
    base 256 256 empty SparseInstance.parameters p256_width p256_odd p256_nontrivial services
    p256ScopedReflection input 2 (first_window_bounds base empty services)
    (later_window_bounds base empty services) (limit := 83911997)
    (preparation_bits.trans_le (by decide)) measured_bits

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
