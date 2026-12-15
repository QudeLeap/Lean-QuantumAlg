/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Phase.Shape
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Suffix.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Aligned.Product

/-! # The actual sparse schedule follows the shared supported two-column induction -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private abbrev SparseChronologySuffixIndex (width : Nat) :=
  WindowIndex (Nat.add width 4)

private abbrev SparseChronologySuffixIndices (width : Nat) :=
  List (SparseChronologySuffixIndex width)

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (witness : Input.Witness capacity scalarWidth)
  (offset : CShape.Value (PointEquality.RawPointShape capacity))

private lemma sparse_pair_clear_from_suffix
    (left right : originalCompleteBranch scalarWidth) (first last : Reference.Index)
    (index : SparseChronologySuffixIndex scalarWidth)
    (remaining : SparseChronologySuffixIndices scalarWidth)
    (History : Type) [finite : Fintype History]
    (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
    (supported : @SparsePairSuffixSupport base capacity scalarWidth empty params within odd
      nontrivial services Reference witness offset left right first last remaining History finite
      state) :
    @pairedWindowClearDomain base capacity scalarWidth empty params within odd nontrivial
      services Reference index History finite state :=
  let position := @positionForWindowIndex _ index
  @sparse_pair_suffix_clear base capacity scalarWidth empty params within odd
    nontrivial services Reference witness offset left right first last position remaining
    History finite state supported

private def sparse_pair_domain_from_paid_steps
    (left right : originalCompleteBranch scalarWidth) (first last : Reference.Index)
    (firstColumn : SparseOriginalOneWindowPhase base capacity scalarWidth empty params
      within odd nontrivial services environment Reference witness offset left first)
    (lastColumn : SparseOriginalOneWindowPhase base capacity scalarWidth empty params
      within odd nontrivial services environment Reference witness offset right last) :=
  let clearAt := @sparse_pair_clear_from_suffix base capacity scalarWidth empty params within odd
    nontrivial services Reference witness offset left right first last
  let window := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services
  let step := pairedFedWindow base capacity scalarWidth empty params within odd nontrivial
    services environment Reference
  let domain := pairedWindowClearDomain base capacity scalarWidth empty params within odd
    nontrivial services Reference
  let outcome := PairedMeasuredOutcome base capacity scalarWidth empty params within odd
    nontrivial services
  let finite := pairedMeasuredOutcomeFinite base capacity scalarWidth empty params within odd
    nontrivial services
  let one := sparse_certified_fed_step base capacity scalarWidth empty params within odd
    nontrivial services environment witness.curve.field Reference
  let labels := sparsePairedSuffixLabel base capacity scalarWidth empty witness offset Reference
  let phases := sparsePairedSuffixPhase base capacity scalarWidth empty
  let legal := SparsePaidSuffixStore base capacity scalarWidth empty params within odd nontrivial
    witness offset
  let amplitude := fun index (_ : outcome index) => Inputs.originalPointWordAmplitude capacity
  let fold := paired_measured_schedule_domain (window := window)
    (PairedExecutionReference scalarWidth Reference)
    step domain outcome finite one (labels left first) (labels right last) (phases left)
    (phases right) legal amplitude firstColumn lastColumn
  fun indices (History : Type) [Fintype History] state supported =>
    PLift.up (fold
      (fun index rest history finite current holds =>
        let remaining := List.cons index rest
        @clearAt index remaining history finite current holds)
      indices History state supported)

private def sparse_column_transport_from_paid_steps
    (branch : originalCompleteBranch scalarWidth) (external : Reference.Index)
    (advance : SparseOriginalOneWindowPhase base capacity scalarWidth empty params within
      odd nontrivial services environment Reference witness offset branch external) :=
  let window := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services
  let step := pairedFedWindow base capacity scalarWidth empty params within odd nontrivial
    services environment Reference
  let domain := pairedWindowClearDomain base capacity scalarWidth empty params within odd
    nontrivial services Reference
  let outcome := PairedMeasuredOutcome base capacity scalarWidth empty params within odd
    nontrivial services
  let finite := pairedMeasuredOutcomeFinite base capacity scalarWidth empty params within odd
    nontrivial services
  let one := sparse_certified_fed_step base capacity scalarWidth empty params within odd
    nontrivial services environment witness.curve.field Reference
  let labels := sparsePairedSuffixLabel base capacity scalarWidth empty witness offset Reference
    branch external
  let phases := sparsePairedSuffixPhase base capacity scalarWidth empty branch
  let legal := SparsePaidSuffixStore base capacity scalarWidth empty params within odd
    nontrivial witness offset
  let amplitude := fun index (_ : outcome index) => Inputs.originalPointWordAmplitude capacity
  let result := actual_fed_column_phase (window := window) environment
    (PairedExecutionReference scalarWidth Reference) step domain outcome finite one labels phases
    legal amplitude advance
  fun indices => PLift.up (result indices)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
