/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Scheduled.Kernel.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Phase.Shape
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.PhaseFold
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Phase.Step

/-! # The sparse window advances one admissible column and all paid rows on its actual record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
    (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
    (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth)
  (modulus : @AffineFieldMatches capacity scalarWidth params witness)
  (large : @FirstWindowLargeOrder capacity scalarWidth witness)
  (legal : @rawOffsetDomain capacity scalarWidth witness offset)
  (good : @originalFirstGoodEvent capacity scalarWidth witness offset branch = true)

-- The actual scheduled state specializes all retained row and phase indices.
include modulus large legal good in
private lemma literal_sparse_phase_and_rows (external : Reference.Index) :
    SparseOriginalOneWindowPhase base capacity scalarWidth empty params within odd nontrivial
      services environment Reference witness offset branch external := by
  dsimp only [SparseOriginalOneWindowPhase, OneWindowPhase]
  intro index rest History historyFinite state clear entry mask current
  let data := @affine_data_at_scheduled_index params capacity scalarWidth witness offset
    branch index modulus large legal good
  let step := @sparse_scheduled_output_at_kernel base capacity scalarWidth empty params
    within odd nontrivial services environment Reference data external index rest History
    historyFinite state clear
  have actual := step entry mask current
  dsimp only [SparseScheduledKernelOutput, output_from_aligned_kernel, output_from_kernel_record,
    sparse_scheduled_output_geometry, scheduled_output_on_return, RowsAndPhase,
    observed_kernel_output, sparse_phase_scheduled_window, sparse_scheduled_kernel_register,
    affine_data_at_scheduled_index, OriginalAffineColumnInputs.witness,
    OriginalAffineColumnInputs.offset, original_affine_branch, original_field_specification, data]
    at actual
  exact actual

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
