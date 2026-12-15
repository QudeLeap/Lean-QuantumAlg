/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.NonGate.Windows
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.MeasurementCount
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Later.Window

/-! # P-256 specializations of the two window inventory bounds -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

noncomputable section

open Execution EncodedBit
open AlgorithmGate (NonGateBound)
open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime

def scopedWindowPool (index : ScopedWindowIndex) :
    ResourcePool (StoredWordInput.model .empty) :=
  NonGate.windowPool scopedMeasurementModulus index

variable (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
  (index : ScopedWindowIndex)

lemma first_window_nonGate :
    NonGateBound (p256ScopedWindowAt base empty .empty index) (scopedWindowPool index) :=
  NonGate.first_step base 256 256 empty SparseInstance.parameters p256_width p256_odd
    p256_nontrivial p256ScopedReflection scopedMeasurementModulus index

lemma later_window_nonGate :
    NonGateBound (p256ScopedLaterWindowAt base empty .empty index) (scopedWindowPool index) :=
  NonGate.later_step base 256 256 empty SparseInstance.parameters p256_width p256_odd
    p256_nontrivial p256ScopedReflection scopedMeasurementModulus index

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
