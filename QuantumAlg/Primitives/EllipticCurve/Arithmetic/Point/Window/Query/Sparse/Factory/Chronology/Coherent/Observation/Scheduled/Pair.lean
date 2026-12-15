/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.LabelSupport
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.PortAlignment
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Aligned.Product
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Initial.Prepared

/-! # Each exact arithmetic cutoff describes the paired labels and original paid input Store -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = [])

private lemma retained_factory_point_wires :
    (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      (chronologicalRetainedContext base capacity scalarWidth empty).quantumLayout.wires :=
  let count := SmallOrder.Preparation.windowBaseCount scalarWidth
  let ctx := Factory.Prepared.context base capacity scalarWidth count empty
  (Factory.Prepared.sameWires base capacity scalarWidth count empty).trans
    (windowResultSameWires ctx (2 * (scalarWidth + 4) + 1))

private def sparsePairedSuffixLabel (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (Reference : Register) (branch : originalCompleteBranch scalarWidth)
    (external : Reference.Index) (rest : List (WindowIndex (scalarWidth + 4))) :=
  pointBranchLabel (ctx := chronologicalRetainedContext base capacity scalarWidth empty)
    (retained_factory_point_wires base capacity scalarWidth empty)
    witness offset Reference (consumedWindows rest) branch external

private def sparsePairedSuffixPhase (branch : originalCompleteBranch scalarWidth)
    (rest : List (WindowIndex (scalarWidth + 4)))
    (store : Store (chronologicalRetainedContext base capacity scalarWidth empty)) : ℂ :=
  let ctx := chronologicalPreparedContext base capacity scalarWidth empty
  chronologicalPhaseAtCut (retainedWindowResults ctx (scalarWidth + 4)) (consumedWindows rest)
    store branch

private def sparsePaidRowValue (params : Arithmetic.Sparse.Parameters)
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (row : ChronologicalPosition scalarWidth)
    (store : Store (chronologicalRetainedContext base capacity scalarWidth empty)) :
    (divisionInputShape capacity).Value :=
  let read := chronologicalDivisionRead base capacity scalarWidth empty params within odd
    nontrivial row
  store.read read

private def paid_suffix_store_checks {Offset Row : Type} (expected : Offset) (paid : Row → Prop)
    (schedule : Prop) (observed : Offset) : Prop :=
  schedule ∧ observed = expected ∧ ∀ row, paid row

private abbrev sparsePaidStoredOffset
    (store : Store (chronologicalRetainedContext base capacity scalarWidth empty)) :
    (PointEquality.RawPointShape capacity).Value :=
  let read := retainedStoredOffset base capacity scalarWidth empty
  Store.read store read

private def SparsePaidSuffixStore (params : Arithmetic.Sparse.Parameters)
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (rest : List (WindowIndex (scalarWidth + 4)))
    (store : Store (chronologicalRetainedContext base capacity scalarWidth empty)) : Prop :=
  let loaded := sparsePaidStoredOffset base capacity scalarWidth empty store
  let rowValues := sparsePaidRowValue base capacity scalarWidth empty params within odd nontrivial
  let legalRow := @chronologicalDivisionDomain capacity scalarWidth
  let each (row : ChronologicalPosition scalarWidth) : Prop :=
    legalRow row witness (rowValues row store)
  let checks := paid_suffix_store_checks offset each
  checks (@ScheduledSuffix (Nat.add scalarWidth 4) rest) loaded

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
