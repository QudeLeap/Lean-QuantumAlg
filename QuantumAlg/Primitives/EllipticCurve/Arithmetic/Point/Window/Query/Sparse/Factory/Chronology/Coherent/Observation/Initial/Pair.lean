/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ReservedStore
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ReachablePair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Compression
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Initial
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.InitialBasis
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.PlacedInput
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.BranchLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.First

/-! # The two good labels start in the same actual paid retained offset ket -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source Query.Sparse.Source.PreparedReset
open ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def initial_pair_support_from_joint_ket
    {Original : Type} [Fintype Original] {Physical Reference : Register}
    (entry : Original) (decision : DecidableEq Original)
    (test : NormalizedVector Reference) (basis : Physical.Index)
    (left right : Reference.Index) (first last : (Physical.prod Reference).Index)
    (ready : Original → Prop) (legal : ready entry)
    (firstEq : (basis, left) = first) (lastEq : (basis, right) = last)
    (support : ∀ row, row ≠ left ∧ row ≠ right → test row = 0) :=
  let ket : NormalizedVector (Physical.prod Reference) :=
    NormalizedVector.prodTensor (NormalizedVector.ket basis) test
  let found := paired_physical_ket_input_support basis test left right support
  let here := supported_singleton_pair_records decision entry ket (basis, left) (basis, right)
    ready legal found
  PLift.up (firstEq ▸ lastEq ▸ here)

private lemma paired_source_label_congr {A B C : Type}
    {old new : A} {first last : B} (reference : C)
    (place : old = new) (source : first = last) :
    (old, (first, reference)) = (new, (last, reference)) := by
  cases place
  cases source
  rfl

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (witness : Input.Witness capacity scalarWidth)

private def preparedObservationBasis
    (store : Store (chronologicalPreparedContext base capacity scalarWidth empty)) :
    (chronologicalPreparedContext base capacity scalarWidth empty).register.Index :=
  let count := SmallOrder.Preparation.windowBaseCount scalarWidth
  Factory.Prepared.basis base capacity scalarWidth count empty
    (Factory.Prepared.label base capacity scalarWidth count empty store)

private def reservedObservationBasis
    (store : Store (chronologicalPreparedContext base capacity scalarWidth empty)) :
    (chronologicalRetainedContext base capacity scalarWidth empty).register.Index :=
  let ctx := chronologicalPreparedContext base capacity scalarWidth empty
  MeasurementCells.basisEquiv ctx 2 (observationReserveCount scalarWidth)
    (preparedObservationBasis base capacity scalarWidth empty store)

private lemma reserved_observation_basis_is_point
    (store : Store (chronologicalPreparedContext base capacity scalarWidth empty))
    (branch : originalCompleteBranch scalarWidth)
    (legal : rawOffsetDomain witness (store.read
      (originalStoredOffset base capacity scalarWidth empty)))
    (good : originalFirstGoodEvent witness
      (store.read (originalStoredOffset base capacity scalarWidth empty)) branch = true) :
    reservedObservationBasis base capacity scalarWidth empty store =
      rawPointBasis (retained_factory_point_wires base capacity scalarWidth empty)
        (affinePrefixRaw witness (store.read (originalStoredOffset base capacity scalarWidth
          empty)) branch 0) := by
  let count := SmallOrder.Preparation.windowBaseCount scalarWidth
  let original := Factory.Prepared.label base capacity scalarWidth count empty store
  let ctx := chronologicalPreparedContext base capacity scalarWidth empty
  let wires := Factory.Prepared.sameWires base capacity scalarWidth count empty
  have allocated := retained_placed_basis (ctx := ctx) wires
    (observationReserveCount scalarWidth) original
  let same := retained_factory_point_wires base capacity scalarWidth empty
  have label := paid_prepared_raw_initial (count := count) empty store witness branch legal good
  exact allocated.trans (congrArg (rawPointBasis same) label)

private def retained_initial_pair_label (Reference : Register)
    (store : Store (chronologicalPreparedContext base capacity scalarWidth empty))
    (branch : originalCompleteBranch scalarWidth) (external : Reference.Index)
    (legal : rawOffsetDomain witness (store.read
      (originalStoredOffset base capacity scalarWidth empty)))
    (good : originalFirstGoodEvent witness
      (store.read (originalStoredOffset base capacity scalarWidth empty)) branch = true) :=
  let width := scalarWidth + 4
  let consumed := primary_schedule_consumed_zero width
  let placed := reserved_observation_basis_is_point base capacity scalarWidth empty witness
    store branch legal good
  let cut := initial_source_cut_label width branch
  let original := paired_source_label_congr external placed cut.symm
  let label := pointBranchLabel (retained_factory_point_wires base capacity scalarWidth empty)
    witness (store.read (originalStoredOffset base capacity scalarWidth empty)) Reference
  let transport := congrArg (fun steps => label steps branch external) consumed
  PLift.up (original.trans transport.symm)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
