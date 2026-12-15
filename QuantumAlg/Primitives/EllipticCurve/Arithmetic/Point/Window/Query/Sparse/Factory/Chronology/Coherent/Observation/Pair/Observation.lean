/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Terminal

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

/-- A single paid observation, including its unmodified hidden state and the chosen bit event. -/
private structure PairedObservation (data : PairedScheduleData window R step) where
  environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations services).Environment
  good : Set (Branch total)
  indices : List (WindowIndex total)
  History : Type
  finiteHistory : Fintype History
  record : Store ctx × (services.HiddenState × History)
  basis : ctx.register.Index
  output : Register
  evaluate : Branch total → output.Index
  event : Branch total → Bool
  read : Store ctx → Branch total
  Mask : Type
  finiteMask : Fintype Mask
  masked : ChronologicalMasks data.outcome indices → Mask
  amplitude : Mask → ℂ

variable {data : PairedScheduleData window R step} (view : PairedObservation data)

attribute [local instance] PairedObservation.finiteHistory PairedObservation.finiteMask

private structure PairedObservation.Supported : Prop where
  columns : data.columns view.good
  safe : data.admits view.good
  initial : data.initial view.good view.indices view.record view.basis
  present : data.legal view.indices view.record.1

private structure PairedObservation.Readout where
  terminal : data.terminal view.good view.read
  fiber : data.fiber view.good view.evaluate
  frequency : data.frequency view.environment view.indices view.record view.read view.masked
  weight : ∀ raw, arithmeticMaskAmplitude data.arithmetic view.indices raw =
    view.amplitude (view.masked raw)
  normalized : ∑ m, ‖view.amplitude m‖ ^ 2 = 1

private def PairedObservation.consistent
    (pullback : Store ctx × (services.HiddenState × view.History) →
      Effect (ctx.register.prod (PairedReference total R))) : Prop :=
  let run := fedWindowSequence window view.environment (PairedReference total R) step
    view.indices view.History
  let effect := recordEventEffect (ctx.register.prod (PairedReference total R))
    (view.event ∘ view.read)
  ∀ input, (run input).effectWeight (fun entry => effect entry.1) = input.effectWeight pullback

private def PairedObservation.tests : Type :=
  @PaidPairTests _ total ctx.register R view.output view.Mask view.finiteMask view.evaluate
    view.event view.record view.basis view.good view.consistent

private abbrev PairedObservation.register (_view : PairedObservation data) :=
  ctx.register.prod (PairedReference total R)

private abbrev PairedObservation.start (row : BranchIndex total R) :=
  pairedPlace (ctx := ctx) view.basis row

private def PairedObservation.pure (test : NormalizedVector view.register) :=
  @ExecutionState.ofValue _ _ _ (Classical.decEq _) view.record (DensityOperator.ofPure test)

private def PairedObservation.allowed (facts : view.Supported)
    (left right : BranchIndex total R) (leftGood : left.1 ∈ view.good)
    (rightGood : right.1 ∈ view.good) :=
  let use := @PairedScheduleData.pairDomain total ctx operations services window R step data
    view.good facts.columns facts.safe left right leftGood rightGood
  PLift.up (@use.down view.indices view.History view.finiteHistory)

private def PairedObservation.present (facts : view.Supported)
    (left right : BranchIndex total R) (leftGood : left.1 ∈ view.good)
    (rightGood : right.1 ∈ view.good) (test : NormalizedVector view.register)
    (supported : TestSupportedOnPair test (view.start left) (view.start right)) :=
  @PairedScheduleData.arrival total ctx operations services window R step data
    view.good view.indices view.History view.finiteHistory view.record view.basis facts.initial
    facts.present left right leftGood rightGood test supported

private def PairedObservation.ready (facts : view.Supported)
    (left right : BranchIndex total R) (leftGood : left.1 ∈ view.good)
    (rightGood : right.1 ∈ view.good) (test : NormalizedVector view.register)
    (supported : TestSupportedOnPair test (view.start left) (view.start right)) :=
  let use := view.allowed facts left right leftGood rightGood
  let arrival := view.present facts left right leftGood rightGood test supported
  PLift.up (use.down (view.pure test) arrival.down)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
