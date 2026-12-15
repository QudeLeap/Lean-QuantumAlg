/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Pair.AdmittedReadoutRecord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Measured.Readout.EventTest

/-! # The measured pair tests the actual observed weight at its certified pure input -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source
open scoped BigOperators

noncomputable section

attribute [local irreducible] windowSequenceDomain

private def decide_retained_record {Record : Type} (_ : Record) : DecidableEq Record :=
  Classical.decEq Record

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (witness : Input.Witness capacity scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))

private def sparse_pair_event_geometry {Entry Stored ReturnedHistory : Type}
    [entryFinite : Fintype Entry] [returnedFinite : Fintype (Stored × ReturnedHistory)]
    (offset : CShape.Value (PointEquality.RawPointShape capacity)) :=
  let width := Nat.add scalarWidth 4
  let register := @SparseObservationRegister base capacity scalarWidth empty Reference
  let output := @sparse_pair_group_register capacity scalarWidth witness offset
  let rawFinite := @sparse_pair_measured_masks_finite base capacity scalarWidth empty params
    within odd nontrivial services
  let finite := @sparse_pair_arithmetic_masks_finite base capacity scalarWidth empty params
    within odd nontrivial services
  @measured_readout_event_test Entry Stored ReturnedHistory _ _ entryFinite returnedFinite
    rawFinite finite register output Reference width

section ActualPair

variable
    (event : Branch (Nat.add scalarWidth 4) → Bool)

variable (left right : BranchIndex (Nat.add scalarWidth 4) Reference)
    (legal : @SparseObservationOffsetLegal base capacity scalarWidth empty services witness
      History original)
    (goodLeft : @SparseObservationAdmissible base capacity scalarWidth empty services Reference
      witness History original left)
    (goodRight : @SparseObservationAdmissible base capacity scalarWidth empty services Reference
      witness History original right)

variable (steps : @PairColumnSteps base capacity scalarWidth empty params
      within odd nontrivial services environment Reference witness History original)
    (initialStore : @PairColumnInitialStore base capacity scalarWidth empty params
      within odd nontrivial services witness History original)

-- The observed test uses the exact measured record of the admitted paired state.
private def actual_sparse_pair_test_from_measured_fields
    (test : @NormalizedVector (@SparseObservationRegister base capacity scalarWidth empty
      Reference))
    (supported : @SparseObservationPairTestSupport base capacity scalarWidth empty services
      Reference History original left right test) :=
  let record := @actualObservationRecord base capacity scalarWidth empty services History original
  let chosen := decide_retained_record record
  let offset := @actualObservationOffset base capacity scalarWidth empty services History original
  let basis := @actualObservationPairBasis base capacity scalarWidth empty services
    Reference History original
  let group := @sparse_observed_pair_group capacity scalarWidth witness offset
  let prepare := @sparse_pair_event_geometry base capacity scalarWidth empty params within
    odd nontrivial services Reference witness _ _ _ _ _ offset
  let measured := @sparse_pair_readout_record base capacity scalarWidth empty params within
    odd nontrivial services environment Reference witness History historyFinite original left right
    legal goodLeft goodRight steps initialStore test supported
  let actual := @prepare _ _ _ _ _ measured
  let checked := actual chosen test rfl
  checked group event basis left right

end ActualPair

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
