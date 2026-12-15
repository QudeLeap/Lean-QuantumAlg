/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.KernelColumn

/-! # The exact chronological Point-column proof acts on the actual arithmetic kernel -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source

noncomputable section

private def certified_named_point_column {R : Register}
    {seen actual : HilbertOperator R} {origin target : R.Index} {weight : ℂ}
    (same : actual = seen) (observed : PointColumnAction seen origin target weight) :
    PLift (PointColumnAction actual origin target weight) :=
  ⟨same_point_operator_column same observed⟩

private def original_arithmetic_column_for_loaded_row
    {params : Arithmetic.Sparse.Parameters} {capacity scalarWidth high low : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
    (column : WindowProgramData params capacity high low ctx bounded)
    {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (rotated : State ctx Reference (services.HiddenState × (History × Unit)))
    (entry : Store ctx × (services.HiddenState × (History × Unit))) :=
  let exactKernel := measured_point_kernel_operator column environment Reference rotated entry
  fun (outcome : CompletePointOutcome column.physical column.source (services := services)) =>
    let operator := (exactKernel outcome).down
    fun (witness : Input.Witness capacity scalarWidth) offset branch position basis modulus width
        domain good large valid =>
      let original := chronological_point_column_action column environment Reference entry
        outcome witness offset branch position basis modulus width domain good large valid
      certified_named_point_column operator original

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
