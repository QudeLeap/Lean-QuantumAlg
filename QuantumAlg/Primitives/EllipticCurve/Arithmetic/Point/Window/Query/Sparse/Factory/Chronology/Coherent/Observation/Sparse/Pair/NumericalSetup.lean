/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Pair.AdmittedReadoutRecord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Measured.Readout.PairNumerics
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Phase.Ends

/-! # Bind the exact retained measurement to the numerical comparison -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source
open scoped BigOperators

noncomputable section

attribute [local irreducible] windowSequenceDomain

private def pair_fiber_of_coordinates {Point Ref : Type} {good : Point → Prop}
    {Legal : Prop} (legal : Legal) {fiber : Point → Point → Ref → Ref → Prop}
    (certified : ∀ first last, Legal → good first → good last →
      ∀ x y, PLift (fiber first last x y)) :
    ∀ (first last : Point × Ref), good first.1 → good last.1 →
      PLift (fiber first.1 last.1 first.2 last.2) :=
  fun first last goodFirst goodLast =>
    certified first.1 last.1 legal goodFirst goodLast first.2 last.2

private def sparse_pair_terminal_phase (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : RuntimeCtx.quantumWires base = List.nil) (Reference : Register)
    (row : BranchIndex (Nat.add scalarWidth 4) Reference)
    (store : Store (chronologicalRetainedContext base capacity scalarWidth empty)) : ℂ :=
  let branch : originalCompleteBranch scalarWidth := row.1
  @sparsePairedSuffixPhase base capacity scalarWidth empty branch [] store

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (witness : Input.Witness capacity scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))

private def sparse_observed_mask_amplitudes :=
  let amplitude := @sparse_pair_mask_amplitude base capacity scalarWidth empty params
    within odd nontrivial services
  let finite := @sparse_pair_arithmetic_masks_finite base capacity scalarWidth empty params
    within odd nontrivial services
  let normal := actual_paired_arithmetic_mask_mass base capacity scalarWidth empty params
    within odd nontrivial services (sparse_observation_indices scalarWidth)
  @finite_mask_amplitudes _ finite amplitude normal

private def sparse_pair_record_terminal :=
  let terminal := @sparse_observed_terminal_label base capacity scalarWidth empty Reference witness
  let offset := @actualObservationOffset base capacity scalarWidth empty services History original
  terminal offset

private def sparse_pair_record_terminal_fiber
    (legal : @SparseObservationOffsetLegal base capacity scalarWidth empty services witness
      History original) :=
  let certified := @sparse_observed_terminal_good_fiber base capacity scalarWidth empty
    Reference witness
  let offset := @actualObservationOffset base capacity scalarWidth empty services History original
  pair_fiber_of_coordinates legal (certified offset)

private def sparse_pair_terminal_coefficient :=
  let ends := @actual_sparse_terminal_phase base capacity scalarWidth empty params within
    odd nontrivial
  fun (row : BranchIndex (Nat.add scalarWidth 4) Reference) => ends row.1

-- The numerical geometry uses the exact arithmetic fields of the measured pair.
private def sparse_pair_numerical_geometry {Entry Stored ReturnedHistory : Type}
    [entryFinite : Fintype Entry] [returnedFinite : Fintype (Stored × ReturnedHistory)]
    (offset : CShape.Value (PointEquality.RawPointShape capacity)) :=
  let width := Nat.add scalarWidth 4
  let register := @SparseObservationRegister base capacity scalarWidth empty Reference
  let output := @sparse_pair_group_register capacity scalarWidth witness offset
  let rawFinite := @sparse_pair_measured_masks_finite base capacity scalarWidth empty params
    within odd nontrivial services
  let arithmetic := PairedArithmeticOutcome base capacity scalarWidth empty params within odd
    nontrivial services
  let mask :=
    @ChronologicalMasks (WindowIndex (Nat.add scalarWidth 4)) arithmetic
      (sparse_observation_indices scalarWidth)
  @measured_readout_pair_numerics Entry Stored ReturnedHistory _ mask entryFinite
    returnedFinite rawFinite register output Reference width

section ActualPair

variable
    (event : Branch (Nat.add scalarWidth 4) → Bool)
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

-- Both restricted rows inherit the concrete terminal fibre of the admitted record.
private def sparse_pair_restricted_fiber :=
  let select := @SparseObservationAdmissible base capacity scalarWidth empty services
    Reference witness History original
  let namedFiber := @sparse_pair_record_terminal_fiber base capacity scalarWidth empty services
    Reference witness History original legal
  let restrict := @restrict_pair_fiber _ select left right goodLeft goodRight
  PLift.up (restrict _ namedFiber)

-- The actual recorded test and numerical masks retain the same paired state.
private def sparse_pair_numerics_at_readout
    (test : @NormalizedVector (@SparseObservationRegister base capacity scalarWidth empty
      Reference))
    (supported : @SparseObservationPairTestSupport base capacity scalarWidth empty services
      Reference History original left right test) :=
  let offset := @actualObservationOffset base capacity scalarWidth empty services History original
  let group := @sparse_observed_pair_group capacity scalarWidth witness offset
  let basis := @actualObservationPairBasis base capacity scalarWidth empty services
    Reference History original
  let final := @sparse_pair_record_terminal base capacity scalarWidth empty services Reference
    witness History original
  let weights := @sparse_observed_mask_amplitudes base capacity scalarWidth empty params
    within odd nontrivial services
  let phase := @sparse_pair_terminal_phase base capacity scalarWidth empty Reference
  let terminal := @sparse_pair_terminal_coefficient base capacity scalarWidth empty params within
    odd nontrivial Reference
  let prepare := @sparse_pair_numerical_geometry base capacity scalarWidth empty params within
    odd nontrivial services Reference witness _ _ _ _ _ offset
  let readout := @sparse_pair_readout_record base capacity scalarWidth empty params within
    odd nontrivial services environment Reference witness History historyFinite original left right
    legal goodLeft goodRight steps initialStore test supported
  let observed := @prepare _ _ _ _ _ readout
  observed basis final group event left right weights phase terminal

end ActualPair

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
