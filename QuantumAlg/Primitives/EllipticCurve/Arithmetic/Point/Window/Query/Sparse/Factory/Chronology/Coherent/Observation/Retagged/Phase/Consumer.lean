/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module



import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Retagged.Phase.Observations
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Return

/-! # Apply an actual native phase to the retagged output and its retained paid rows -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window
  QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel

private structure PhaseConsumer where
  accepts : Prop
  produces : Prop
  advance : accepts → PLift produces

private def phase_consumer_of_map {Initial Final : Prop} (advance : Initial → PLift Final) :
    PhaseConsumer :=
  @PhaseConsumer.mk Initial Final advance

private def phase_consumer_for_observation {ctx : RuntimeCtx .quantum} {width : Nat}
    {R : Register} (references : BitPosition width → CWriteRef ctx (.finite 2))
    (branch : Branch width) (index : WindowIndex width) (rest : List (WindowIndex width))
    (basis : Nat → R.Index) (arithmetic : ℂ) (legal : Store ctx → Prop)
    (entry : Store ctx) (observation : RetaggedPhaseObservations ctx R)
    (scheduled : ScheduledSuffix (index :: rest)) (rows : legal observation.returned) :
    PhaseConsumer :=
  let transport := @recorded_phase_for_scheduled_suffix ctx width R references branch
  let advance := transport entry observation.rawStore observation.returned index rest scheduled
    basis observation.raw observation.actual arithmetic observation.sameOperator
    observation.sameStore (fun _ => legal observation.returned) rows
  phase_consumer_of_map advance


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
