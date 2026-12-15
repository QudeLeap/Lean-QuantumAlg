/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Key.Refs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Index

/-! # The shared paid row references and the literal chronological index read one Store -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Query.Sparse.Source.PreparedReset

open Execution Sampling Sampling.Recovery ClassicalRoutines.EllipticCurve Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private lemma retry_operand_at_chronological_index (index : WindowIndex (scalarWidth + 4)) :
    actualRetryPaidOperandRead base capacity scalarWidth empty params within odd nontrivial
      (positionForWindowIndex index) =
    retryPaidTableOperand base capacity scalarWidth empty params within odd nontrivial index := by
  unfold actualRetryPaidOperandRead retryPaidTableOperand
  rw [chronologicalIndex_positionForWindowIndex]

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
