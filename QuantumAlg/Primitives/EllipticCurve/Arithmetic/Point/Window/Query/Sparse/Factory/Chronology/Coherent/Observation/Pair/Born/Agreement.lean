/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Labels
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.BasisEffect
import all QuantumAlg.Primitives.EllipticCurve.FullRange.Source

/-! # Assemble a positive same-mask effect from recorded pair tests -/

namespace QuantumAlg.EllipticCurve

open Execution EllipticCurve.FullRange EllipticCurve.FullRange.FreeWidth
open EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Query.Sparse.Source

noncomputable section

private def SameMaskPaidEffect {width : Nat} {Reference Output : Register}
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (good : Set (Branch width)) (weight : NormalizedVector Reference → ℝ) : Prop :=
  let ideal := branchEffect width Output evaluate event Reference
  ∃ measured : Effect ((Geometry.branchRegister width).prod Reference),
    (∀ left right : BranchIndex width Reference, left.1 ∈ good → right.1 ∈ good →
      measured.matrix left right = ideal.matrix left right) ∧
    ∀ reference, measured.weight (DensityOperator.ofPure (Geometry.sourceState width reference)) =
      weight reference

private def PaidPairTests
    {Record : Type} {width : Nat} {Local Reference Output : Register}
    {Mask : Type} [finite : Fintype Mask] (evaluate : Branch width → Output.Index)
    (event : Branch width → Bool)
    (record : Record) (basis : Local.Index) (good : Set (Branch width))
    (consistent : (Record → Effect (Local.prod
      ((Geometry.branchRegister width).prod Reference))) → Prop) : Type :=
  let full := Local.prod ((Geometry.branchRegister width).prod Reference)
  let place : BranchIndex width Reference → full.Index := fun row => (basis, row)
  ∀ (pullback : Record → Effect full), consistent pullback →
    ∀ left right : BranchIndex width Reference, left.1 ∈ good → right.1 ∈ good →
    ∀ test : NormalizedVector full,
      TestSupportedOnPair test (place left) (place right) →
      @ActualPairTest width full Output Reference Mask finite evaluate event place left right
        (pullback record) test

private lemma same_mask_paid_effect_from_pair_tests
    {Record : Type} {width : Nat} {Local Reference Output : Register}
    {Mask : Type} [Fintype Mask] (evaluate : Branch width → Output.Index)
    (event : Branch width → Bool)
    (record : Record) (basis : Local.Index) (good : Set (Branch width))
    (weight : NormalizedVector Reference → ℝ)
    {consistent : (Record → Effect (Local.prod
      ((Geometry.branchRegister width).prod Reference))) → Prop}
    (observed : ∃ pullback, consistent pullback ∧
      ∀ reference : NormalizedVector Reference,
        ((pullback record).basisSliceEffect basis).weight
          (DensityOperator.ofPure (Geometry.sourceState width reference)) = weight reference)
    (testAt : PaidPairTests (Mask := Mask) evaluate event record basis good consistent) :
    SameMaskPaidEffect evaluate event good weight := by
  obtain ⟨pullback, agrees, mass⟩ := observed
  refine ⟨(pullback record).basisSliceEffect basis, ?_, mass⟩
  intro left right goodLeft goodRight
  exact paired_source_effect_matrix evaluate event (pullback record) basis left right
    (testAt pullback agrees left right goodLeft goodRight)

private def same_mask_paid_effect_at_generator_power
    {G Record : Type} [group : Group G] (width : Nat) (Local Reference : Register)
    {Mask : Type} [finite : Fintype Mask]
    (problem : @FiniteCyclicDLP.KnownOrderProblem G group) (power : Nat) :=
  let output := @pair_output_register G group width problem power
  let evaluate := @group_labels_at_generator_power G group width problem power
  PLift.up (@same_mask_paid_effect_from_pair_tests Record width Local Reference output Mask
    finite evaluate)

end

end QuantumAlg.EllipticCurve
