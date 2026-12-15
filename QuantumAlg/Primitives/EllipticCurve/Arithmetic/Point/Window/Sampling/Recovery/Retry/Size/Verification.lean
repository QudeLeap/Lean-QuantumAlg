/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Classical.Retained.Size

/-! # Verification cells are allocated once and reused by every subsequent window cycle -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalRoutines.EllipticCurve Sampling
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma first_verifier_static_size {ctx : RuntimeCtx .quantum} {capacity scalarWidth : Nat}
    (services : ClassicalOracleModel) (input : CInputRef ctx (Input.shape capacity scalarWidth))
    (results : BitPosition (scalarWidth + 4) → CWriteRef ctx (.finite 2)) :
    (verifyRetainedOutcomes services input results).size =
      1214 * (scalarWidth + 4) + 268 := by
  have five : (verificationShapes capacity scalarWidth).length = 5 := rfl
  simp only [verifyRetainedOutcomes, Circuit.circuit_seq_size, RetainedCells.allocate_size,
    CandidateCheck.Native.Nearest.stored_verification_static_size, five]
  omega

private lemma later_verifier_static_size (base : RuntimeCtx .quantum)
    {capacity scalarWidth : Nat} (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (input : CInputRef base (Input.shape capacity scalarWidth)) :
    (retryVerify base capacity scalarWidth empty services input).size =
      1214 * (scalarWidth + 4) + 256 := by
  unfold retryVerify
  rw [CandidateCheck.Native.Nearest.stored_verification_static_size]

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
