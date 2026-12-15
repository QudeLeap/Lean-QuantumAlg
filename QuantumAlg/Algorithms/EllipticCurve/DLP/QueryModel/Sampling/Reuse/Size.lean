/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Sampling.Reuse
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Sampling
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Measurement.Size

/-! # Stored size of the original retained declared-query sampler -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.QueryModel
namespace Sampling.Reuse

open Execution

noncomputable section

variable {p : Nat} {E : PrimeFieldShortWeierstrass p}

/-- The original bank preparation, measured-cell allocations and reset cell. -/
lemma initialCode_size (I : ECDLPInstance E) :
    (initialCode I).size = 2 * sampleWidth I + 5 := by
  have prepare : (Sampling.preparationCode I).size = 1 := rfl
  have allocated : (Sampling.allocationCode I).size = 2 * sampleWidth I + 1 :=
    MeasurementCells.allocate_size (model := executionModel I) (Sampling.bankContext I) 2
      (sampleWidth I)
  have base : (Sampling.initialCode I).size = 2 * sampleWidth I + 3 := by
    rw [Sampling.initialCode, Circuit.circuit_seq_size, prepare, allocated]
    omega
  calc
    (initialCode I).size = 1 + (Sampling.initialCode I).size + 1 := rfl
    _ = _ := by rw [base]; omega

/-- Store both physical resets, the placed unitary and every measured-cell readout. -/
lemma code_size_le {allowAllocation : Bool} (I : ECDLPInstance E)
    (expansion : FiniteCyclicDLP.OrderExpansion I.subgroupOrder) (resetBound nativeBound : Nat)
    (resets : (reset (allowAllocation := allowAllocation) I).size ≤ resetBound)
    (native : (nativeProgram I expansion).size ≤ nativeBound) :
    (code (allowAllocation := allowAllocation) I expansion).size ≤
      5 + 2 * resetBound + nativeBound + 2 * sampleWidth I := by
  have readouts_length : (readouts I).length = sampleWidth I := List.length_ofFn
  rw [code, Circuit.circuit_seq_size, Circuit.circuit_seq_size, Circuit.circuit_seq_size,
    Circuit.circuit_unitary_size, Circuit.measurementSequence_size, readouts_length]
  omega

end

end Sampling.Reuse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.QueryModel
