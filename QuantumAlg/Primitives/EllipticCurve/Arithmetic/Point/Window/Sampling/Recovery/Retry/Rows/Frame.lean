/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Protected
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code

/-! # All retries observe the original shared read-only operand frame -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private lemma retry_table_frame_eq (index row : Sampling.WindowIndex (scalarWidth + 4)) :
    let current := retryWindowData base capacity scalarWidth empty params within odd
      nontrivial index
    let carried := retryWindowData base capacity scalarWidth empty params within odd nontrivial row
    current.frame = carried.frame :=
  rfl

private lemma retry_division_operands_work_free
    (index row : Sampling.WindowIndex (scalarWidth + 4)) :
    let current := retryWindowData base capacity scalarWidth empty params within odd
      nontrivial index
    let carried := retryWindowData base capacity scalarWidth empty params within odd nontrivial row
    ∀ key ∈ current.frame.workKeys,
      key ∉ (divisionOperands carried.frame carried.row).storageKeys := by
  intro current carried
  have same : current.frame = carried.frame :=
    retry_table_frame_eq base capacity scalarWidth empty params within odd nontrivial index row
  rw [same]
  exact division_operands_work_free carried.frame carried.row

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
