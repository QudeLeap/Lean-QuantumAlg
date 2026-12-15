/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Ready
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Labels
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Mask.Amplitude

/-! # The paid pair test has an admitted physical schedule and the exact measured records -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] windowSequenceDomain

private def sparse_pair_group_register (capacity scalarWidth : Nat)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity)) : Register :=
  let problem := ECDLP.Canonical.problem witness.instanceData
  let power := (@rawOffsetAffineData capacity scalarWidth witness offset).1
  pair_output_register (Nat.add scalarWidth 4) problem power

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (witness : Input.Witness capacity scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))

private def sparse_observed_test_kernel (spec : ModulusSpec capacity) :=
  sparse_certified_fed_product base capacity scalarWidth empty params within odd nontrivial
    services environment spec Reference (schedule (Nat.add scalarWidth 4))

private def sparse_observed_pair_field : ModulusSpec capacity :=
  witness.curve.field

private def sparse_observed_pair_group
    (offset : CShape.Value (PointEquality.RawPointShape capacity)) :=
  let problem := ECDLP.Canonical.problem witness.instanceData
  let power := (@rawOffsetAffineData capacity scalarWidth witness offset).1
  group_labels_at_generator_power (Nat.add scalarWidth 4) problem power

private def sparse_observation_indices (scalarWidth : Nat) :=
  schedule (Nat.add scalarWidth 4)

@[instance_reducible] private def sparse_pair_arithmetic_masks_finite :=
  let finite := pairedArithmeticOutcomeFinite base capacity scalarWidth empty params within odd
    nontrivial services
  chronologicalMaskFintype finite (sparse_observation_indices scalarWidth)

@[instance_reducible] private def sparse_pair_measured_masks_finite :=
  let finite := pairedMeasuredOutcomeFinite base capacity scalarWidth empty params within odd
    nontrivial services
  chronologicalMaskFintype finite (sparse_observation_indices scalarWidth)

private def sparse_pair_mask_amplitude :=
  let arithmetic := PairedArithmeticOutcome base capacity scalarWidth empty params within odd
    nontrivial services
  let amplitude := fun index (_ : arithmetic index) => Inputs.originalPointWordAmplitude capacity
  arithmeticMaskAmplitude amplitude (sparse_observation_indices scalarWidth)

private def sparse_pair_result_frequency :=
  let ctx := chronologicalPreparedContext base capacity scalarWidth empty
  let results := @retainedWindowResults ctx (Nat.add scalarWidth 4)
  storedRoundFrequencies results

private def sparse_observed_terminal_label
    (offset : CShape.Value (PointEquality.RawPointShape capacity)) :=
  let wires := retained_factory_point_wires base capacity scalarWidth empty
  let outer := chronologicalRetainedContext base capacity scalarWidth empty
  let point := @pointBranchLabel capacity scalarWidth outer wires witness offset Reference
    (completedWindowCount (Nat.add scalarWidth 4))
  fun (row : BranchIndex (Nat.add scalarWidth 4) Reference) => point row.1 row.2

private def sparse_observed_terminal_good_fiber
    (offset : CShape.Value (PointEquality.RawPointShape capacity)) :=
  terminal_good_branch_fiber (retained_factory_point_wires base capacity scalarWidth empty)
    witness offset Reference

private def sparse_pair_reservation :=
  let context := chronologicalPreparedContext base capacity scalarWidth empty
  MeasurementCells.allocate (model := Call.Control.model services) context 2
    (observationReserveCount scalarWidth)

private abbrev ReservedSparsePairHistory (History : Type) :=
  History × (sparse_pair_reservation base capacity scalarWidth empty services).Path

@[instance_reducible] private def sparse_pair_history_finite :
    Fintype (ReservedSparsePairHistory base capacity scalarWidth empty services History) :=
  let reserve := sparse_pair_reservation base capacity scalarWidth empty services
  @instFintypeProd History reserve.Path historyFinite (Circuit.pathFintype reserve)

private def SparsePairScheduleReady {RetainedHistory : Type}
    [retainedHistoryFinite : Fintype RetainedHistory]
    (state : RetainedPairedState base capacity scalarWidth empty services Reference
      RetainedHistory) : Prop :=
  let width := Nat.add scalarWidth 4
  let context := chronologicalRetainedContext base capacity scalarWidth empty
  let ref := PairedExecutionReference scalarWidth Reference
  let window := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services
  let step := pairedFedWindow base capacity scalarWidth empty params within odd nontrivial
    services environment Reference
  let domain := pairedWindowClearDomain base capacity scalarWidth empty params within odd
    nontrivial services Reference
  @windowSequenceDomain width context BitWord.model services window ref step domain
    (sparse_observation_indices scalarWidth) RetainedHistory retainedHistoryFinite state

private def sparse_pair_measured_view {RetainedHistory : Type}
    [retainedHistoryFinite : Fintype RetainedHistory] (spec : ModulusSpec capacity)
    (state : RetainedPairedState base capacity scalarWidth empty services Reference RetainedHistory)
    (record : AffinePointNativeRecord
      (outer := chronologicalRetainedContext base capacity scalarWidth empty)
      services RetainedHistory)
    (ready : @SparsePairScheduleReady base capacity scalarWidth empty params within odd
      nontrivial services environment Reference RetainedHistory retainedHistoryFinite state) :=
  let kernel := @sparse_observed_test_kernel base capacity scalarWidth empty params within odd
    nontrivial services environment Reference spec RetainedHistory retainedHistoryFinite state
  let readout := @sparse_recorded_frequency_at_initial base capacity scalarWidth empty
    params within odd nontrivial services environment spec Reference RetainedHistory
    retainedHistoryFinite state
  let measured := kernel ready
  let observed := readout ready record
  Prod.mk measured observed

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
