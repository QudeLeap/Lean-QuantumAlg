/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Pair.ReindexedPlaced
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Pair.AdmittedReadoutRecord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Paid.PairRecordAdmission

/-! # The actual measured pair yields its columns at the directly recorded masks -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source
open scoped BigOperators

noncomputable section

attribute [local irreducible] windowSequenceDomain

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (witness : Input.Witness capacity scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))
  (left right : BranchIndex (Nat.add scalarWidth 4) Reference)
  (legal : @SparseObservationOffsetLegal base capacity scalarWidth empty services witness
    History original)
  (goodLeft : @SparseObservationAdmissible base capacity scalarWidth empty services Reference
    witness History original left)
  (goodRight : @SparseObservationAdmissible base capacity scalarWidth empty services Reference
    witness History original right)
  (steps : @PairColumnSteps base capacity scalarWidth empty params
    within odd nontrivial services environment Reference witness History original)
  (initialStore : @PairColumnInitialStore base capacity scalarWidth empty params
    within odd nontrivial services witness History original)
  (test : NormalizedVector (SparseObservationRegister base capacity scalarWidth empty
    Reference))
  (supported : @SparseObservationPairTestSupport base capacity scalarWidth empty services
    Reference History original left right test)

attribute [local irreducible] chronologicalIndex positionForWindowIndex

-- The selected measured row fixes dependent phase and mask indices.
private def sparse_readout_columns_at_row :=
  let columns := @sparse_pair_phase_with_reindexed_basis base capacity scalarWidth empty
    params within odd nontrivial services environment Reference witness History original legal steps
  let observed := @sparse_pair_readout_record base capacity scalarWidth empty
    params within odd nontrivial services environment Reference witness History historyFinite
    original left right legal goodLeft goodRight steps initialStore test supported
  let finite := @sparse_pair_measured_masks_finite base capacity scalarWidth empty
    params within odd nontrivial services
  let tag := @MeasuredPairReadout.frequency _ _ _ _ _ _ _ _ finite _ _ _ _ _ _ observed
  let select := fun raw => (tag.index raw).2
  let same := tag.mask
  fun row good => columns row good select same

-- The admitted retained state and History determine the observed column.
private def sparse_readout_columns_at_actual_state :=
  let columns := @sparse_readout_columns_at_row base capacity scalarWidth empty params
    within odd nontrivial services environment Reference witness History historyFinite original
    left right legal goodLeft goodRight steps initialStore test supported
  let history := ReservedSparsePairHistory base capacity scalarWidth empty services History
  let finite := @sparse_pair_history_finite base capacity scalarWidth empty services History
    historyFinite
  let state := @sparse_measured_test_input base capacity scalarWidth empty services Reference
    History historyFinite original test
  let ready := @sparse_actual_typed_test_state_ready base capacity scalarWidth empty params within
    odd nontrivial services environment Reference witness History historyFinite original left right
    legal goodLeft goodRight steps initialStore test supported
  fun row good =>
    let atMask := columns row good
    let atHistory := @atMask history finite
    let atState := atHistory state
    atState ready

-- The actual record supplies both paid rows and their original placement.
private def sparse_pair_readout_columns :=
  let columns := @sparse_readout_columns_at_actual_state base capacity scalarWidth empty params
    within odd nontrivial services environment Reference witness History historyFinite original
    left right legal goodLeft goodRight steps initialStore test supported
  let entry := @actualObservationRecord base capacity scalarWidth empty services History original
  let paid := @actual_reserved_pair_record_is_legal base capacity scalarWidth empty params within
    odd nontrivial services witness History original initialStore
  let first := @sparse_observation_start_phase base capacity scalarWidth empty params within
    odd nontrivial
  let admitted := @SparseObservationAdmissible base capacity scalarWidth empty services
    Reference witness History original
  let choose := @admissible_pair_row _ admitted left right goodLeft goodRight
  fun row selected =>
    let good := choose row selected
    let atState := columns row good
    let atRecord := atState entry
    let withRows := atRecord paid
    withRows (first row.1 entry.1)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
