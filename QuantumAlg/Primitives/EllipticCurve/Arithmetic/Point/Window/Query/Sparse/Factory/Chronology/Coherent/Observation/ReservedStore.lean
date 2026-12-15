/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Initial.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Reset
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Operands
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.First
import QuantumAlg.Core.Execution.Measurement.Cells.Inputs

/-! # The original positive paid record carries every row into the pure reserved observation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source Query.Sparse.Source.PreparedReset
open ClassicalRoutines.EllipticCurve

noncomputable section

private def PositiveStoreDomain {ctx : RuntimeCtx .quantum} {Reference : Register}
    {History : Type} [Fintype History] (state : State ctx Reference History)
    (ready : Store ctx → Prop) : Prop :=
  ∀ entry, 0 < (state.block entry).mass → ready entry.1

private lemma read_retained_selection {ctx : RuntimeCtx .quantum}
    {shape : CShape} (count : Nat) (store : Store ctx)
    (original : CInputRef ctx shape)
    (retained : CInputRef (MeasurementCells.context ctx 2 count) shape)
    (lifted : MeasurementCells.liftInput 2 original count = retained) :
    (MeasurementCells.pushStore 2 count store).read retained = store.read original := by
  rw [← lifted, MeasurementCells.read_pushStore_liftInput]

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (witness : Input.Witness capacity scalarWidth)

private abbrev observationReserveCount (width : Nat) := retainedCellCount (Nat.add width 4)

private def reservedObservationStore
    (original : Store (chronologicalPreparedContext base capacity scalarWidth empty)) :
    Store (chronologicalRetainedContext base capacity scalarWidth empty) :=
  MeasurementCells.pushStore 2 (observationReserveCount scalarWidth) original

private lemma observation_reserve_reads_original_offset
    (store : Store (chronologicalPreparedContext base capacity scalarWidth empty)) :
    (reservedObservationStore base capacity scalarWidth empty store).read
        (retainedStoredOffset base capacity scalarWidth empty) =
      store.read (originalStoredOffset base capacity scalarWidth empty) :=
  MeasurementCells.read_pushStore_liftInput 2 (observationReserveCount scalarWidth) store
    (originalStoredOffset base capacity scalarWidth empty)

private lemma observation_reserve_reads_original_row
    (store : Store (chronologicalPreparedContext base capacity scalarWidth empty))
    (row : ChronologicalPosition scalarWidth) :
    sparsePaidRowValue base capacity scalarWidth empty params within odd nontrivial row
        (reservedObservationStore base capacity scalarWidth empty store) =
      store.read (originalDivisionRead base capacity scalarWidth empty params within odd
        nontrivial row) :=
  read_retained_selection (observationReserveCount scalarWidth) store _ _
    (chronological_division_read_lifted base capacity scalarWidth empty params within odd
      nontrivial row)

private def ReservedObservationInitialStore
    (original : Store (chronologicalPreparedContext base capacity scalarWidth empty)) : Prop :=
  SparsePaidSuffixStore base capacity scalarWidth empty params within odd nontrivial witness
    (original.read (originalStoredOffset base capacity scalarWidth empty))
    (schedule (scalarWidth + 4)) (reservedObservationStore base capacity scalarWidth empty original)

private lemma reserved_observation_initial_store_of_rows
    (original : Store (chronologicalPreparedContext base capacity scalarWidth empty))
    (rows : ∀ row : ChronologicalPosition scalarWidth,
      chronologicalDivisionDomain row witness
        (original.read (originalDivisionRead base capacity scalarWidth empty params within odd
          nontrivial row))) :
    ReservedObservationInitialStore base capacity scalarWidth empty params within odd
      nontrivial witness original := by
  refine ⟨initial_scheduled_suffix (scalarWidth + 4),
    observation_reserve_reads_original_offset base capacity scalarWidth empty original, ?_⟩
  intro row
  have exactRead := observation_reserve_reads_original_row base capacity scalarWidth empty
    params within odd nontrivial original row
  exact (congrArg (chronologicalDivisionDomain row witness) exactRead).mpr (rows row)

variable (services : ClassicalOracleModel)
  (input : CInputRef base (Input.shape capacity scalarWidth))
  (environment : (Call.Control.model services).Environment) (Reference : Register)
  {History : Type} [Fintype History]
  (state : State base Reference (services.HiddenState × History))

private lemma actual_prepared_record_reserves_initial_suffix
    (valid : PositiveReadDomain state input (Input.valid witness))
    (large : FirstWindowLargeOrder witness) :
    PositiveStoreDomain
      (paidPreparedState base capacity scalarWidth empty services input environment Reference state)
      (ReservedObservationInitialStore base capacity scalarWidth empty params within odd
        nontrivial witness) := by
  intro entry live
  apply reserved_observation_initial_store_of_rows
  intro row
  exact prepared_chronological_division_reads base capacity scalarWidth empty params within odd
    nontrivial row services input environment Reference state witness valid large entry live

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
