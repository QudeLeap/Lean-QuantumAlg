/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Pair.Test
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Observed.Weight
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Born.AtPower

/-! # One positive effect describes the actual paid record and all its coherent good pairs -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] windowSequenceDomain

private def use_paid_pair_observation {Observation : Prop} (observed : PLift Observation)
    {Tests : Type} {Conclusion : Prop}
    (effect : Observation → Tests → Conclusion) (tests : Tests) : PLift Conclusion :=
  PLift.up (effect observed.down tests)

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (witness : Input.Witness capacity scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))

private def sparse_observed_weight_for_event (event : Branch (Nat.add scalarWidth 4) → Bool) :=
  let certify := @sparse_paid_history_observation base capacity scalarWidth empty params within odd
    nontrivial services environment Reference History historyFinite original witness.curve.field
  certify event

private def sparse_born_local_register : Register :=
  let retained := chronologicalRetainedContext base capacity scalarWidth empty
  retained.register

private def sparse_born_offset_power : Nat :=
  let offset := @actualObservationOffset base capacity scalarWidth empty services History original
  let coordinates := @rawOffsetAffineData capacity scalarWidth witness
  (coordinates offset).1

private def sparse_born_good_rows : Set (Branch (Nat.add scalarWidth 4)) :=
  let offset := @actualObservationOffset base capacity scalarWidth empty services History original
  let admitted := actualAdmissibleBranches witness offset
  fun row => row ∈ admitted

private def sparse_born_from_observed_test_family
    (event : Branch (Nat.add scalarWidth 4) → Bool) :=
  let width := Nat.add scalarWidth 4
  let record := @actualObservationRecord base capacity scalarWidth empty services History original
  let basis := @reservedObservationBasis base capacity scalarWidth empty original.1
  let localRegister := @sparse_born_local_register base capacity scalarWidth empty
  let problem := ECDLP.Canonical.problem witness.instanceData
  let power := @sparse_born_offset_power base capacity scalarWidth empty services witness History
    original
  let finite := @sparse_pair_arithmetic_masks_finite base capacity scalarWidth empty
    params within odd nontrivial services
  let start := @same_mask_paid_effect_for_group_labels _ _ _ width localRegister
    Reference _ finite problem power
  let good := @sparse_born_good_rows base capacity scalarWidth empty services witness History
    original
  let exactWeight := @sparse_paid_continuation_weight base capacity scalarWidth empty params
    within odd nontrivial services environment Reference History original event
  let consume := @start event record basis good exactWeight
  let accepted := @sparse_observed_weight_for_event base capacity scalarWidth empty params
    within odd nontrivial services environment Reference witness History historyFinite original
    event
  let useObservation := @use_paid_pair_observation _ accepted
  @useObservation _ _ (@consume _)

-- The measured Born proof uses the exact retained pair, readout and original reference.
private def sparse_paid_same_mask_record_of_steps (event : Branch (scalarWidth + 4) → Bool)
    (legal : @SparseObservationOffsetLegal base capacity scalarWidth empty services witness
      History original)
    (steps : SparseObservedColumnSteps base capacity scalarWidth empty params within odd nontrivial
      services environment Reference witness
      (actualObservationOffset base capacity scalarWidth empty services original))
    (rows : ReservedObservationInitialStore base capacity scalarWidth empty params
      within odd nontrivial witness original.1) :=
  let certify := @sparse_born_from_observed_test_family base capacity scalarWidth empty params
    within odd nontrivial services environment Reference witness History historyFinite original
    event
  let construct := @actual_sparse_pair_test base capacity scalarWidth empty params within odd
    nontrivial services environment Reference witness History historyFinite original event
  certify (fun pullback agrees left right goodLeft goodRight
      test supported =>
    let actual := construct left right legal goodLeft goodRight steps rows test supported pullback
    actual (agrees _))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
