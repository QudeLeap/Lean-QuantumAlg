/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Numerical

/-! # A measured pair test for every common pullback of the recorded schedule -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype ExecutionState.effectWeight

variable {total : Nat} {ctx : RuntimeCtx .quantum} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}
  {window : WindowIndex total → WindowCircuit ctx operations services}
  {R : Register} {step : WindowStepState window ((Geometry.branchRegister total).prod R)}

variable {data : PairedScheduleData window R step} (view : PairedObservation data)

attribute [local instance] PairedObservation.finiteHistory PairedObservation.finiteMask

private def PairedObservation.testKernel (readout : view.Readout)
    (test : NormalizedVector view.register) (ready : view.validInput test)
    (left right : BranchIndex total R) :=
  letI := chronologicalMaskFintype data.finite view.indices
  let measured := view.measured test ready
  let index := view.reindex readout test ready
  let decision := Classical.decEq (Store ctx × (services.HiddenState × view.History))
  test_measured_pair_from_store decision view.record test measured rfl view.evaluate view.event
    view.start left right view.read index

private def PairedObservation.paidTests (facts : view.Supported)
    (readout : view.Readout) : view.tests := by
  intro pullback consistent left right leftGood rightGood test supported
  let ready := (view.ready facts left right leftGood rightGood test supported).down
  let checked := view.numerical facts readout test ready left right leftGood rightGood
  let kernel := view.testKernel readout test ready left right
  exact kernel pullback (consistent (view.pure test)) checked

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
