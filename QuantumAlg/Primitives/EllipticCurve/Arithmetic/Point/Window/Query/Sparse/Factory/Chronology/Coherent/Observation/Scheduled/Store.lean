/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Pair

/-! # A measured return preserves the selected offset and all remaining paid input rows -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma preserve_paid_rows {Store Row Value : Type} (read : Row → Store → Value)
    (admitted : Row → Value → Prop) (before after : Store)
    (same : ∀ row, read row after = read row before)
    (ready : ∀ row, admitted row (read row before)) :
    ∀ row, admitted row (read row after) :=
  fun row => (congrArg (admitted row) (same row)).mpr (ready row)

private lemma preserve_paid_offset {Store Row Value Offset : Type} (read : Row → Store → Value)
    (offset : Store → Offset) (project : Value → Offset) (before after : Store) (row : Row)
    (atRow : ∀ store, project (read row store) = offset store)
    (same : read row after = read row before) :
    offset after = offset before :=
  (atRow after).symm.trans ((congrArg project same).trans (atRow before))

private lemma advance_paid_suffix {Store Row Value Offset : Type} {width : Nat}
    (read : Row → Store → Value) (offset : Store → Offset) (project : Value → Offset)
    (allowed : Row → Value → Prop) (before after : Store) (seed : Offset) (row : Row)
    (index : WindowIndex width) (rest : List (WindowIndex width))
    (current : ScheduledSuffix (index :: rest) ∧ offset before = seed ∧
      ∀ coordinate, allowed coordinate (read coordinate before))
    (atRow : ∀ store, project (read row store) = offset store)
    (same : ∀ coordinate, read coordinate after = read coordinate before) :
    ScheduledSuffix rest ∧ offset after = seed ∧
      ∀ coordinate, allowed coordinate (read coordinate after) :=
  ⟨(scheduled_suffix_cons index rest current.1).2.2,
    (preserve_paid_offset read offset project before after row atRow (same row)
      ).trans current.2.1,
    preserve_paid_rows read allowed before after same current.2.2⟩

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private lemma sparse_paid_row_read_offset (row : ChronologicalPosition scalarWidth)
    (store : Store (chronologicalRetainedContext base capacity scalarWidth empty)) :
    let observed := sparsePaidRowValue base capacity scalarWidth empty params within odd
      nontrivial row store
    observed.first = store.read (retainedStoredOffset base capacity scalarWidth empty) := rfl

private def PaidSuffixRowsUnchanged
    (before after : Store (chronologicalRetainedContext base capacity scalarWidth empty)) : Prop :=
  let read := sparsePaidRowValue base capacity scalarWidth empty params within odd nontrivial
  ∀ row, read row after = read row before

private def same_paid_read_advances_suffix
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (index : WindowIndex (scalarWidth + 4)) (rest : List (WindowIndex (scalarWidth + 4))) :=
  let position := positionForWindowIndex index
  let read := sparsePaidRowValue base capacity scalarWidth empty params within odd nontrivial
  let offsetRef := retainedStoredOffset base capacity scalarWidth empty
  let offsetRead := sparse_paid_row_read_offset base capacity scalarWidth empty params
    within odd nontrivial position
  let project (value : CShape.Value (divisionInputShape capacity)) := value.first
  let ready := fun row => chronologicalDivisionDomain row witness
  fun original returned current same => PLift.up (advance_paid_suffix read
    (fun store => store.read offsetRef) project ready original returned offset position
    index rest current offsetRead same)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
