/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.ChronologyCore
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Reindexed.ChronologicalColumns

/-! # Normalize the paid chronological columns at the actual reindexed arithmetic mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (witness : Input.Witness capacity scalarWidth)
  (offset : CShape.Value (PointEquality.RawPointShape capacity))

private def sparse_paid_columns_with_measured_mask
    (branch : originalCompleteBranch scalarWidth) (external : Reference.Index)
    (advance : SparseOriginalOneWindowPhase base capacity scalarWidth empty params within
      odd nontrivial services environment Reference witness offset branch external) :=
  let window := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services
  let step := pairedFedWindow base capacity scalarWidth empty params within odd nontrivial
    services environment Reference
  let domain := pairedWindowClearDomain base capacity scalarWidth empty params within odd
    nontrivial services Reference
  let mask := PairedArithmeticOutcome base capacity scalarWidth empty params within odd
    nontrivial services
  let width := pairedActualReadoutWidth capacity scalarWidth
  let finite := pairedMeasuredOutcomeFinite base capacity scalarWidth empty params within odd
    nontrivial services
  let one := sparse_certified_fed_step base capacity scalarWidth empty params within odd
    nontrivial services environment witness.curve.field Reference
  let labels := sparsePairedSuffixLabel base capacity scalarWidth empty witness offset Reference
    branch external
  let phases := sparsePairedSuffixPhase base capacity scalarWidth empty branch
  let legal := SparsePaidSuffixStore base capacity scalarWidth empty params within odd
    nontrivial witness offset
  let amplitude := fun index (_ : mask index) => Inputs.originalPointWordAmplitude capacity
  let result := normalized_chronological_reindexed_columns (window := window) environment
    (PairedExecutionReference scalarWidth Reference) step domain mask width finite one labels
    phases legal amplitude advance
  @result (schedule (Nat.add scalarWidth 4))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
