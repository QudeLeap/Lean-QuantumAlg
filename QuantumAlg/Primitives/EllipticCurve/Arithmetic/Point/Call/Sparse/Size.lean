/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Size
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program

/-! # Stored sizes of sparse arithmetic placements in actual windows -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse

namespace Parameters

open Execution EncodedBit

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Sparse.Parameters params capacity ctx) {services : ClassicalOracleModel}

/-- The actual native circuit stores both the physical placement and unitary embedding. -/
lemma native_size (body : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum) :
    (physical.native (services := services) body).size = 2 + body.size := by
  simp only [native, MeasuredUncompute.Recompute.Hybrid.Native.native, StoredPhase.nativeAt,
    Circuit.circuit_unitary_size, unitaryOfEqualWires_size]
  omega

lemma window_size (body : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum) :
    (Window.suffixProgram capacity body).size = 1 + body.size :=
  UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size (15 + Window.extraWidth capacity) body

end

end Parameters

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
