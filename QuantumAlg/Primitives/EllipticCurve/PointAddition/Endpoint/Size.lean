/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.EllipticCurve.PointAddition.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.EllipticCurve.PointAddition.Endpoint.Execution
import all QuantumAlg.Primitives.EllipticCurve.PointAddition.Endpoint.Construction
import all QuantumAlg.Primitives.EllipticCurve.PointAddition.ExceptionalCleanup
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Algorithm.Unitary.Endpoint
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size

/-! # Static size of the native controlled point-addition endpoint -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ControlledPointAddition

noncomputable section

variable [params : Arithmetic.VariableModularMul.Parameters]

open GenericPointAddition.ExceptionalCleanup

/-- Count the exact gate list and physical placement used by the public point-addition theorem. -/
lemma algorithm_codeSize_le (E : PrimeFieldShortWeierstrass params.modulus.val)
    [Fact params.modulus.val.Prime] (Q : AffinePoint E) :
    (Execution.algorithm E Q).run.code.size ≤ codeSizeLimit params.width := by
  have word : (program E Q).size ≤ 2 * circuitDepthBound params.width + 1 := by
    have count : (translationGates (E := E) (Q := Q)).length ≤ circuitDepthBound params.width :=
      by
        rw [← translationGateLengthBoundFor_eq_closed params.width]
        simpa only [translationGateLengthBound] using
          translationGates_length_le (E := E) (Q := Q)
    exact EncodedBit.GateSpec.gateSpec_programList_size_le (QubitLayout.canonical _) .empty
      (translationGates (E := E) (Q := Q)) _ count
  have placed : (Execution.program E Q).size = 1 + (program E Q).size := by
    unfold Execution.program
    exact QuantumAlg.Execution.unitaryOfEqualWires_size _ _ _ _
  change 1 + (Execution.program E Q).size ≤ codeSizeLimit params.width
  rw [placed]
  unfold codeSizeLimit
  omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ControlledPointAddition
