/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Born.Agreement

/-! # Specialize the same-mask agreement at the supplied group label -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def PaidPairObservation
    {Record : Type} {width : Nat} {Local Reference : Register}
    (record : Record) (basis : Local.Index) (weight : NormalizedVector Reference → ℝ)
    (consistent : (Record → Effect (Local.prod
      ((Geometry.branchRegister width).prod Reference))) → Prop) : Prop :=
  ∃ pullback, consistent pullback ∧
    ∀ reference, ((pullback record).basisSliceEffect basis).weight
      (DensityOperator.ofPure (Geometry.sourceState width reference)) = weight reference

private lemma same_mask_paid_effect_for_group_labels
    {G Record : Type} [group : Group G] (width : Nat) (Local Reference : Register)
    {Mask : Type} [finite : Fintype Mask]
    (problem : @FiniteCyclicDLP.KnownOrderProblem G group) (power : Nat) :
    let evaluate := @group_labels_at_generator_power G group width problem power
    ∀ (event : Branch width → Bool) (record : Record) (basis : Local.Index)
      (good : Set (Branch width)) (weight : NormalizedVector Reference → ℝ)
      {consistent : (Record → Effect (Local.prod
        ((Geometry.branchRegister width).prod Reference))) → Prop},
      PaidPairObservation record basis weight consistent →
      PaidPairTests (Mask := Mask) evaluate event record basis good consistent →
      SameMaskPaidEffect evaluate event good weight :=
  let output := @pair_output_register G group width problem power
  let evaluate := @group_labels_at_generator_power G group width problem power
  @same_mask_paid_effect_from_pair_tests Record width Local Reference output Mask finite evaluate


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
