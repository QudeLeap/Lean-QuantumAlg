/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Schedule
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Resources.Reflection.Fast.P256
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.Sparse.Resources.Call
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Arithmetic

/-! # The tighter measured P-256 rates instantiate both full and tail windows -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window

noncomputable section

private def p256Rates : Cost.Rates where
  kernel := fixedKernel
  gates := SparseInstance.CallNumbers.gateBound
  time := SparseInstance.CallNumbers.timeBound
  reflection
    | .toffoli => 3314
    | .cnot => 514
    | .singleQubit => 0
  reflectionTime := 3828

private lemma p256_rates : Cost.Certified SparseInstance.parameters 256 p256Rates where
  width := rfl
  kernel := kernel_valid
  gates := fun slot kind c => SparseInstance.CallNumbers.callGateEnvelope_le slot kind c
  time := fun slot kind => SparseInstance.CallNumbers.callTimeEnvelope_le slot kind
  reflect := by
    intro within c
    cases c with
    | toffoli => exact fast_reflection_resources.1
    | cnot => exact fast_reflection_resources.2.1
    | singleQubit => exact fast_reflection_resources.2.2.1
  reflectTime := fun _ => fast_reflection_resources.2.2.2

private def scopedRoundGateLimit : AlgorithmGate.Coordinate → Nat
  | .toffoli => 33090911096
  | .cnot => 27044965348
  | .singleQubit => 8566954224

private def scopedRoundTimeLimit : Nat := 57061814638

private lemma p256_round_gates (c : AlgorithmGate.Coordinate) :
    p256Rates.roundGates 256 256 c = scopedRoundGateLimit c := by
  cases c <;> decide +kernel

private lemma p256_round_time : p256Rates.roundTime 256 256 = scopedRoundTimeLimit := by
  decide +kernel

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
