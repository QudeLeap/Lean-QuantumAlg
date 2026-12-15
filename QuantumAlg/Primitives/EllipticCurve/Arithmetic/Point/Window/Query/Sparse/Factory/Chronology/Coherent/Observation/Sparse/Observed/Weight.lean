/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.InitialPair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.StoredFrequency
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Weight.ReservedWitness

/-! # The continuation weight comes from the same reserved paid record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window
  QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def observed_weight_at_pure_basis {model : ExecutionModel}
    {pre : RuntimeCtx model.kind} {History : Type} (count : Nat)
    (windows : Circuit model (MeasurementCells.context pre 2 count)
      (MeasurementCells.context pre 2 count) true)
    (environment : model.Environment)
    (Reference : Register) (event : Store (MeasurementCells.context pre 2 count) → Bool)
    (original : Store pre × (model.HiddenState × History)) (basis : pre.register.Index)
    (reference : NormalizedVector Reference) : ℝ :=
  let reserve := @MeasurementCells.allocate model pre 2 count
  let input := DensityOperator.ofPure (NormalizedVector.prodTensor
    (NormalizedVector.ket basis) reference)
  ((reserve.seq windows).effectPullback environment Reference
    (fun entry => recordEventEffect _ event entry.1) original).weight input

private def on_stored_frequency {ctx : RuntimeCtx .quantum} {width : Nat}
    (results : BitPosition width → CWriteRef ctx (.finite 2)) (event : Branch width → Bool) :
    Store ctx → Bool :=
  fun store => event (@storedRoundFrequencies ctx width results store)

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register)
  {History : Type} [historyFinite : Fintype History]
  (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))

private def sparse_paid_store_event (event : Branch (Nat.add scalarWidth 4) → Bool) :
    Store (chronologicalRetainedContext base capacity scalarWidth empty) → Bool :=
  let width := Nat.add scalarWidth 4
  let context := chronologicalPreparedContext base capacity scalarWidth empty
  let retained := chronologicalRetainedContext base capacity scalarWidth empty
  let results := retainedWindowResults context width
  @on_stored_frequency retained width results event

private def sparse_paid_continuation_weight
    (event : Branch (Nat.add scalarWidth 4) → Bool) (reference : NormalizedVector Reference) : ℝ :=
  let model := Call.Control.model services
  let context := chronologicalPreparedContext base capacity scalarWidth empty
  let count := observationReserveCount scalarWidth
  let weight := @observed_weight_at_pure_basis model context History count
  let prepared := @preparedObservationBasis base capacity scalarWidth empty original.1
  let windows := @sparseLiteralSchedule base capacity scalarWidth empty params within odd
    nontrivial services
  let observed := @sparse_paid_store_event base capacity scalarWidth empty event
  weight windows environment Reference observed original prepared reference

private def sparse_paid_history_observation (spec : ModulusSpec capacity)
    (event : Branch (Nat.add scalarWidth 4) → Bool) :=
  let prepared := preparedObservationBasis base capacity scalarWidth empty original.1
  let observe := sparse_paid_store_event base capacity scalarWidth empty event
  actual_sparse_reserved_source_observation base capacity scalarWidth empty params within odd
    nontrivial services environment Reference spec original prepared observe

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
