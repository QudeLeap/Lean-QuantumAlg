/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Observation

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

private def PairedObservation.validInput (test : NormalizedVector view.register) : Prop :=
  windowSequenceDomain window (PairedReference total R) step data.domain
    view.indices view.History (view.pure test)

variable (facts : view.Supported) (readout : view.Readout)
  (test : NormalizedVector view.register) (ready : view.validInput test)

private def PairedObservation.measured :=
  data.product view.environment view.indices view.History (view.pure test) ready

private def PairedObservation.reindex :=
  readout.frequency (view.pure test) ready

private def PairedObservation.column (row : BranchIndex total R) (allowed : row.1 ∈ view.good) :=
  let action := @PairedScheduleData.activeColumns total ctx operations services window R step
    data view.environment view.good view.indices view.History view.finiteHistory view.record
    facts.columns facts.present (view.pure test) ready row allowed
  let found := view.reindex readout test ready
  PLift.up (transport_mask_column (facts.initial row allowed) action.down found.index
    view.masked view.amplitude readout.weight found.mask)

variable (left right : BranchIndex total R) (leftGood : left.1 ∈ view.good)
  (rightGood : right.1 ∈ view.good)

include leftGood rightGood in
private lemma PairedObservation.chosen (row : BranchIndex total R)
    (picked : row = left ∨ row = right) : row.1 ∈ view.good := by
  rcases picked with rfl | rfl
  · exact leftGood
  exact rightGood

private abbrev PairedObservation.returned :=
  let code := sequenceCode window view.indices
  Store ctx × (services.HiddenState × (view.History × code.Path))

private def PairedObservation.indexed :=
  letI := chronologicalMaskFintype data.finite view.indices
  let measured := view.measured test ready
  let index := view.reindex readout test ready
  @actual_reindexed_pair_numerical_columns total view.register view.output R view.returned _
    view.Mask (measured.kernel.operator view.record) (measured.kernel.record view.record)
    index.index

private def PairedObservation.numericalStep :=
  let paid := view.indexed readout test ready
  @paid view.start (fun row => data.label row []) (fun entry => view.read entry.1)
    view.amplitude (fun row entry => data.phase row [] entry.1) view.finiteMask view.evaluate
    view.event left right

private def PairedObservation.numericalAction :=
  let choose := view.chosen left right leftGood rightGood
  PLift.up (fun row (picked : row = left ∨ row = right) =>
    (view.column facts readout test ready row (choose row picked)).down)

private def PairedObservation.numericalOutput :=
  let choose := view.chosen left right leftGood rightGood
  let action := view.numericalAction facts readout test ready left right leftGood rightGood
  let ending := fun row (picked : row = left ∨ row = right) (entry : view.returned) =>
    readout.terminal row (choose row picked) entry.1
  view.numericalStep readout test ready left right action.down ending

private def PairedObservation.numerical :=
  let index := view.reindex readout test ready
  let choose := view.chosen left right leftGood rightGood
  let same := fun row col (a : row = left ∨ row = right) (b : col = left ∨ col = right) =>
    readout.fiber row col (choose row a) (choose col b)
  let paid := view.numericalOutput facts readout test ready left right leftGood rightGood
  paid index.frequency readout.normalized same

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
