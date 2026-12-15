/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Retry
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.MeasurementCount
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Schedule.NativeLimits
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Run

/-! # Instantiate the shared retry ledger at the P-256 rates and three attempts -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window
open Arithmetic.Point.Window.Cost (NativeGateBound NativeTimeBound)

noncomputable section

private def scopedThreeGateCap : AlgorithmGate.Coordinate → Nat
  | .toffoli => 99272733288
  | .cnot => 81134896044
  | .singleQubit => 25700867624

private lemma three_gates (c : AlgorithmGate.Coordinate) :
    p256Rates.totalGates 256 256 2 c ≤ scopedThreeGateCap c := by
  unfold Cost.Rates.totalGates Cost.Rates.firstGates Cost.Rates.laterGates
  rw [p256_round_gates]
  cases c <;> decide +kernel

private lemma three_time : p256Rates.totalTime 256 256 2 ≤ 171185448791 := by
  unfold Cost.Rates.totalTime
  rw [p256_round_time]
  decide +kernel

variable (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
  (services : ClassicalOracleModel) (input : CInputRef base (Input.shape 256 256))

private lemma three_attempts :
    Cost.Bounded (p256ScopedRetryRun base empty services input 3).code
      (p256Rates.totalGates 256 256 2) (p256Rates.totalTime 256 256 2) :=
  Cost.positive p256_rates scopedMeasurementModulus base 256 empty p256_width p256_odd
    p256_nontrivial services input 2

attribute [local irreducible] Circuit.resourcePool Circuit.quantumTime Circuit.Path

lemma p256_scoped_three_round_gate_bound (focus : AlgorithmGate.Coordinate) :
    NativeGateBound focus (p256ScopedRetryRun base empty services input 3).code
      (scopedThreeGateCap focus) :=
  fun path =>
    ((three_attempts base empty services input).count focus path).trans (three_gates focus)

lemma p256_scoped_three_round_time_bound :
    NativeTimeBound (p256ScopedRetryRun base empty services input 3).code 171185448791 :=
  fun path => ((three_attempts base empty services input).clock path).trans three_time

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
