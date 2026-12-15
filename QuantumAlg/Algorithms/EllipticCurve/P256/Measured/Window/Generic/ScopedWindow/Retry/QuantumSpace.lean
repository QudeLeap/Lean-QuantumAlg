/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Run
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Preparations
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Schedule
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Scoped.Preparation
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Layout.Qubit.Quantum
import all QuantumAlg.Core.Execution.Trace.AuxiliaryResident
import all QuantumAlg.Core.Execution.Trace.WireRetention

/-! # Resident and auxiliary qubit peaks of the actual scoped P-256 retry -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit ClassicalRoutines.EllipticCurve

noncomputable section

private lemma p256ScopedRetryOutput_dimensions (base : RuntimeCtx .quantum)
    (empty : base.quantumWires = []) (dimension : ℕ+) :
    (ScopedRetryOutput base empty).residentSpace (.quantumSystems dimension) =
      if (2 : ℕ+) = dimension then 854 else 0 :=
  QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped.output_dimensions
    base 256 256 empty dimension commonBank_width

/-- The actual positive-round path peaks at 854 resident qubits and at most 854 auxiliary. -/
private lemma p256ScopedRetryRun_qubitPeaks (base : RuntimeCtx .quantum)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape 256 256)) (laterCount : Nat) :
    let code := (p256ScopedRetryRun base empty services input (laterCount + 1)).code
    ∀ path : code.Path,
      code.peakResidentSpace path (.quantumSystems (2 : ℕ+)) = 854 ∧
      code.peakAuxiliarySpace path (.quantumSystems (2 : ℕ+)) ≤ 854 :=
  QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped.quantum_peaks services
    (p256ScopedRetryRun base empty services input (laterCount + 1)).code 2
    (n := 854) (p256ScopedRetryOutput_dimensions base empty 2)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
