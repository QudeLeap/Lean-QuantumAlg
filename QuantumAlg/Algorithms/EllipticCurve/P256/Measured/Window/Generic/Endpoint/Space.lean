/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Circuit
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Retry.Space.Attempts
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.QuantumSpace
import all QuantumAlg.Components.Classical.EllipticCurve.Input.Context
import all QuantumAlg.Core.Execution.Trace.ClassicalRoles
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Scoped.Preparation
import all QuantumAlg.Core.Execution.Trace.AuxiliaryResident

/-! # Resident and auxiliary bounds for the borrowed-input three-attempt circuit -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window

noncomputable section

open Execution ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

attribute [local irreducible] Circuit.peakResidentSpace Circuit.peakAuxiliarySpace

lemma endpoint_bit_bounds (path : endpointRun.code.Path) :
    endpointRun.code.peakResidentSpace path .classicalBits ≤ 83914049 ∧
    endpointRun.code.peakAuxiliarySpace path .classicalBits ≤ 83911997 := by
  have resident := scoped_three_round_peak endpointPre endpointEmpty .empty endpointInput path
  have auxiliary := Circuit.peakAuxiliaryClassical_le_of_resident endpointRun.code path
    83911997 resident
  have empty : endpointPre.auxiliarySpace = 0 := Input.Context.auxiliarySpace .quantum 256 256
  rw [endpoint_borrowed_classicalBits] at resident
  rw [empty, Pi.zero_apply, Nat.add_zero] at auxiliary
  exact ⟨resident, auxiliary⟩

lemma endpoint_quantum_bounds (path : endpointRun.code.Path) (dimension : ℕ+) :
    endpointRun.code.peakResidentSpace path (.quantumSystems dimension) =
        (if (2 : ℕ+) = dimension then 854 else 0) ∧
      endpointRun.code.peakAuxiliarySpace path (.quantumSystems dimension) ≤
        (if (2 : ℕ+) = dimension then 854 else 0) :=
  QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped.quantum_peaks .empty
    endpointRun.code dimension
    (p256ScopedRetryOutput_dimensions endpointPre endpointEmpty dimension) path

private lemma literal_peak {pool : SpacePool .quantum} {bits : Nat}
    (classical : pool .classicalBits ≤ bits)
    (quantum : ∀ dimension : ℕ+, pool (.quantumSystems dimension) ≤
      if (2 : ℕ+) = dimension then 854 else 0) :
    pool ≤ SpacePool.ofCounts [(.classicalBits, bits), (.quantumSystems 2, 854)] := by
  intro axis
  cases axis with
  | classicalBits => simpa [SpacePool.ofCounts] using classical
  | quantumSystems dimension => simpa [SpacePool.ofCounts] using quantum dimension

/-- The 2052 borrowed input bits occur only in the resident allowance. -/
lemma endpoint_classical_space_le (path : endpointRun.code.Path) :
    endpointRun.code.peakResidentSpace path ≤
        SpacePool.ofCounts [(.classicalBits, 83914049), (.quantumSystems 2, 854)] ∧
      endpointRun.code.peakAuxiliarySpace path ≤
        SpacePool.ofCounts [(.classicalBits, 83911997), (.quantumSystems 2, 854)] :=
  ⟨literal_peak (endpoint_bit_bounds path).1
      (fun d => (endpoint_quantum_bounds path d).1.le),
    literal_peak (endpoint_bit_bounds path).2
      (fun d => (endpoint_quantum_bounds path d).2)⟩

end

end QuantumAlg.EllipticCurve.P256.Measured.Window
