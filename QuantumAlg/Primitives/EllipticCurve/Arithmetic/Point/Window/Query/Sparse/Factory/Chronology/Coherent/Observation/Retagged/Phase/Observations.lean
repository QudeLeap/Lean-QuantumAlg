/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.AlignedRows

/-! # The scheduled outcome carries its actual raw and retagged observations -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window
  QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def phase_observations_for_records {Entry Mask : Type}
    {ctx : RuntimeCtx .quantum} {R : Register}
    {raw actual : Entry → Mask → HilbertOperator R}
    {rawStore returned : Entry → Mask → Store ctx}
    (projection : ∀ entry mask,
      PLift (actual entry mask = raw entry mask) ×
        PLift (returned entry mask = rawStore entry mask)) :
    Entry → Mask → RetaggedPhaseObservations ctx R :=
  fun entry mask =>
    let selected := projection entry mask
    phase_observations_of_equalities selected.1 selected.2

private def ObservationReturns {ctx : RuntimeCtx .quantum} {R : Register}
    (observation : RetaggedPhaseObservations ctx R) (tagged : Store ctx) : Prop :=
  observation.returned = tagged

private lemma projected_observation_returns_aligned_readback {Entry Mask : Type}
    {ctx : RuntimeCtx .quantum} {R : Register}
    {raw actual : Entry → Mask → HilbertOperator R}
    {rawStore returned : Entry → Mask → Store ctx}
    (projection : ∀ entry mask,
      PLift (actual entry mask = raw entry mask) ×
        PLift (returned entry mask = rawStore entry mask))
    (entry : Entry) (mask : Mask) :
    ObservationReturns (phase_observations_for_records projection entry mask)
      (retagged_readback_store (projection entry mask).2) :=
  rfl

attribute [local irreducible] raw_fed_aligned_projections

private abbrev ObservedReadbackLaw := { statement : Prop // statement }

private def observed_readback_law_of_proof {statement : Prop}
    (proof : statement) : ObservedReadbackLaw :=
  ⟨statement, proof⟩

private def retained_observed_readback_law : ObservedReadbackLaw :=
  observed_readback_law_of_proof <|
    fun {params capacity rows high low total start before later ctx} bank fit {S} coordinates
        services environment spec Reference {History : Type} [historyFinite : Fintype History]
        state clear {last} same entry mask =>
      let projected := @aligned_readback_projections params capacity rows high low total start
        before later ctx bank fit S coordinates services environment spec Reference History
        historyFinite state clear last same
      projected_observation_returns_aligned_readback projected entry mask

private lemma named_observation_returned_eq_aligned_readback :
    retained_observed_readback_law.val :=
  retained_observed_readback_law.property

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
