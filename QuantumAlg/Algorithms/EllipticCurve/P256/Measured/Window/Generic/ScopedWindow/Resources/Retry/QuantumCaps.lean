/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Schedule
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Accounting
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Retry.RunLimits
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.MeasurementCount
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Preparations.Coordinate
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.QuantumSpace
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Run

/-! # The seven quantum resource bounds of the same actual three-round P-256 program -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Cost (NativeGateBound NativeTimeBound)

noncomputable section

private structure P256QuantumCaps {services : ClassicalOracleModel}
    {before after : RuntimeCtx .quantum}
    (code : Circuit (StoredWordInput.model services) before after) : Prop where
  qubitPeaks : ∀ path : code.Path,
    code.peakResidentSpace path (.quantumSystems (2 : ℕ+)) = 854 ∧
    code.peakAuxiliarySpace path (.quantumSystems (2 : ℕ+)) ≤ 854
  toffoli : NativeGateBound .toffoli code 99272733288
  cnot : NativeGateBound .cnot code 81134896044
  singleQubit : NativeGateBound .singleQubit code 25700867624
  quantumTime : NativeTimeBound code 171185448791
  measurements : RetryMeasurementBound code 215432
  preparations : preparationCoordinateWithin code (2 : ℕ+) 854

variable (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
  (services : ClassicalOracleModel) (input : CInputRef base (Input.shape 256 256))

attribute [local irreducible] Circuit.resourcePool Circuit.quantumTime

/-- All seven bounds apply to the paths of the original three-round scoped retry. -/
private lemma p256ScopedRetryRun_three_quantum_caps :
    P256QuantumCaps (p256ScopedRetryRun base empty services input 3).code :=
  { qubitPeaks := p256ScopedRetryRun_qubitPeaks base empty services input 2
    toffoli := p256_scoped_three_round_gate_bound base empty services input .toffoli
    cnot := p256_scoped_three_round_gate_bound base empty services input .cnot
    singleQubit := p256_scoped_three_round_gate_bound base empty services input .singleQubit
    quantumTime := p256_scoped_three_round_time_bound base empty services input
    measurements := p256ScopedRetryRun_three_measurements_le base empty services input
    preparations := p256ScopedRetryRun_qubitPreparations_le base empty services input 2 }

/-- The resource certificate applies to the run with the original 2052-bit borrowed input. -/
private lemma p256ScopedRetryRun_three_quantum_caps_with_input_width :
    (Input.shape 256 256).bitWidth = 2052 ∧
      P256QuantumCaps (p256ScopedRetryRun base empty services input 3).code :=
  ⟨commonInput_width, p256ScopedRetryRun_three_quantum_caps base empty services input⟩

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
