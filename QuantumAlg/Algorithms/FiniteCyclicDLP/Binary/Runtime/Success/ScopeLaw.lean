/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Facts
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Success.Body
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Retry.Ready

/-! # The two original result laws in the actual borrowed-input scope -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace RetryController
open Geometry (ofProblem)

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)

private lemma scope_body_law_of_record (nontrivial : source.order ≠ 1)
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source) {inner : RuntimeCtx .quantum}
    (stage : ScopedRounds (ofProblem source) G inner)
    (destinations : Fin (capacity (ofProblem source)) →
      Fin (OrderPreparation.width source + OrderPreparation.width source) →
        CWriteRef inner (.finite 2))
    (keys : RetainedSlotRefs source stage.inputs.order stage.reset stage.reads destinations)
    (exactReadouts : stage.readouts = fun slot =>
      nativeReadout (ofProblem source) stage.same (destinations slot))
    (exactSamples : stage.samples = actualSample source destinations)
    (noBorrowed : inner.borrowedQuantumWires = [])
    (borrowed : BorrowedRead stage.inputs.order ∧ BorrowedRead stage.inputs.generator ∧
      BorrowedRead stage.inputs.target)
    (orderAside : ControlAside stage.reads stage.inputs.order)
    (generatorAside : ControlAside stage.reads stage.inputs.generator)
    (targetAside : ControlAside stage.reads stage.inputs.target)
    (calibrate : Circuit ((ofProblem source).model G) inner inner)
    (calibration : RetryController.into (model := (ofProblem source).model G) stage.inputs.order
      stage.retry = calibrate)
    (record : Store inner → stage.preparation.Path)
    (prepared : Circuit.HasStoreUnitaryRecordOn
      (fun store => (store.read stage.inputs.order).toNat = source.order) stage.preparation
      (fun store => (store, record store))
      (fun _ => sourcePreparation stage.same source.order_pos (Geometry.ofProblem_order_fits source)
        fits (Binary.Oracle.interpretation source)) (proofEnvironment source))
    {Reference : Register} {H : Type} [Fintype H]
    (state : State inner Reference (((ofProblem source).model G).HiddenState × H))
    (normal : state.IsNormalized)
    (admitted : PositiveStores state (fun store => stage.inputs.Matches store source))
    (ready : SamplingReady source stage.inputs.order stage.reads (calibratedCount source)
      (calibrate.execute (proofEnvironment source) Reference state)) :
    programOutput (proofEnvironment source) state normal
      (fun store => store.read (.storage stage.output.toCStorageRef))
      (ScopedRounds.body (ofProblem source) G stage) =
      (calibratedSampleLaw source).map (calibratedRecoveredOutcome source nontrivial) := by
  let geom := ofProblem source
  let count := calibratedCount source
  obtain ⟨order, generator, target⟩ := borrowed
  let calibrated := calibrate.execute (proofEnvironment source) Reference state
  have calibratedNormal : calibrated.IsNormalized :=
    (calibrate.execute_mass (proofEnvironment source) Reference state).trans normal
  let readouts := fun slot => nativeReadout geom stage.same (destinations slot)
  let samples := actualSample source destinations
  let sampling := selectedSampling stage.reads (capacity geom) Fin.val
    (actualRound source stage.same stage.preparation stage.qubits stage.reset destinations)
  have fitCount : count ≤ capacity geom := cappedRetryCount_le_capacity source nontrivial
  have fitSlots : capacity geom ≤ 2 ^ countBits (geom).orderWidth := (Nat.lt_size_self _).le
  have retained := originalSampling_retainedLaw source stage.inputs.order stage.preparation
    stage.same stage.qubits stage.reset stage.reads destinations keys fits
    (Geometry.ofProblem_order_fits source) record prepared count fitCount fitSlots
    calibrated calibratedNormal ready
  have sampledAdmitted := samplingState_matches source stage.inputs calibrate sampling
    order generator target noBorrowed state admitted
  have sampleAside (slot : Fin (capacity geom)) : ControlAside stage.reads (samples slot) :=
    let relation := keys.sampleApart slot
    ⟨relation.1, relation.2.1⟩
  have finish := rounds_original_output (ctx := inner)
    (countWidth := countBits (geom).orderWidth) (capacity := capacity geom)
    source nontrivial stage.inputs stage.reads samples stage.output calibrate sampling
    orderAside generatorAside targetAside sampleAside fitSlots fitCount
    (Reference := Reference) (History := H) state normal
  have distribution := finish sampledAdmitted retained.2.countValue retained.1
  let body := fun (control : Circuit ((ofProblem source).model G) inner inner) observed sample =>
    roundsWithPreparation stage.preparation stage.inputs stage.same stage.qubits stage.reset
      control stage.reads (capacity geom) observed sample stage.output
  have exactCalibration : ScopedRounds.body geom G stage =
      body calibrate stage.readouts stage.samples :=
    congrArg (fun control => body control stage.readouts stage.samples) calibration
  have exactObservations := congrArg (fun observed => body calibrate observed stage.samples)
    exactReadouts
  have exactArguments := congrArg (fun sample => body calibrate readouts sample) exactSamples
  have exactBody := exactCalibration.trans (exactObservations.trans exactArguments)
  have constructed : body calibrate readouts samples =
      calibrate.seq (sampling.seq (recover stage.inputs stage.reads (capacity geom) samples
        stage.output)) := rfl
  have unchanged := congrArg (programOutput (proofEnvironment source) state normal
    (fun store => store.read (.storage stage.output.toCStorageRef))) (exactBody.trans constructed)
  exact unchanged.trans distribution

private lemma scopedRoundsAt_body_law (nontrivial : source.order ≠ 1)
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    {inner : RuntimeCtx .quantum}
    (cells : Cells inner (controlShapes (ofProblem source) ++ retryShapes (ofProblem source)))
    (distinct : cells.Distinct) (lift : Transport (resultContext (ofProblem source) G) inner)
    (separated : cells.TransportSeparated lift)
    (same : (resultContext (ofProblem source) G).quantumWires = inner.quantumWires)
    (extension : WorkspacePrefix (resultContext (ofProblem source) G) inner)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State inner Reference (((ofProblem source).model G).HiddenState × H))
    (normal : state.IsNormalized)
    (admitted : PositiveStores state (fun store =>
      (loadedScope (ofProblem source) G fits cells distinct lift same extension).inputs.Matches
        store source))
    (seeded : BasisSeeded.Holds inner.quantumLayout.zeroLabel state) :
    let stage := loadedScope (ofProblem source) G fits cells distinct lift same extension
    programOutput (proofEnvironment source) state normal
      (fun store => store.read (.storage stage.output.toCStorageRef))
      (ScopedRounds.body (ofProblem source) G stage) =
      (calibratedSampleLaw source).map (calibratedRecoveredOutcome source nontrivial) := by
  let geom := ofProblem source
  let stage := loadedScope geom G fits cells distinct lift same extension
  have empty := canonicalScope_no_borrowed geom G extension
  have borrowed := scopedInputs_borrowed geom G fits cells distinct lift same extension
  have ready := scopedRoundsAt_calibrated_ready source nontrivial fits cells distinct lift same
    extension state normal admitted seeded
  obtain ⟨record, prepared⟩ := scopedRoundsAt_prepare_record geom G fits cells distinct lift same
    extension source.order_pos (Geometry.ofProblem_order_fits source) (proofEnvironment source)
  let destinations := liftedSampleCell geom G (capacity geom) (scopedReadoutCarry geom G lift)
  have keys := scopedRoundsAt_slotRefs source fits cells distinct lift separated same extension
  have controls {shape : CShape} (read : CInputRef (resultContext geom G) shape) :=
    (scopedRead_controls geom G fits cells distinct lift same extension separated read).1
  have exactInputs := scopedRoundsAt_borrowed_inputs geom G fits cells distinct lift same extension
  change stage.inputs = (resultInputs geom G).lift lift at exactInputs
  have orderAside : ControlAside stage.reads stage.inputs.order := by
    rw [exactInputs]
    exact controls (resultInputs geom G).order
  have generatorAside : ControlAside stage.reads stage.inputs.generator := by
    rw [exactInputs]
    exact controls (resultInputs geom G).generator
  have targetAside : ControlAside stage.reads stage.inputs.target := by
    rw [exactInputs]
    exact controls (resultInputs geom G).target
  have actualRefs := scopedRoundsAt_readouts geom G fits cells distinct lift same extension
  have actualReadouts : stage.readouts = (fun slot => nativeReadout geom stage.same
      (destinations slot)) := by
    funext slot
    exact List.ofFn_injective (actualRefs slot).1
  have actualSamples : stage.samples = actualSample source destinations :=
    funext (fun slot => (actualRefs slot).2)
  let calibrate := RetryController.into (model := geom.model G) stage.inputs.order stage.retry
  exact scope_body_law_of_record source nontrivial fits stage destinations keys actualReadouts
    actualSamples empty borrowed orderAside generatorAside targetAside calibrate rfl
    record prepared state normal admitted ready

private lemma canonicalScope_body_law (nontrivial : source.order ≠ 1)
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State (seedContext source) Reference (((ofProblem source).model G).HiddenState × H))
    (normal : state.IsNormalized)
    (admitted : PositiveStores state (fun store =>
      (actualScope (ofProblem source) G fits).inputs.Matches store source))
    (seeded : BasisSeeded.Holds (seedContext source).quantumLayout.zeroLabel state) :
    let stage := actualScope (ofProblem source) G fits
    programOutput (proofEnvironment source) state normal
      (fun store => store.read (.storage stage.output.toCStorageRef))
      (ScopedRounds.body (ofProblem source) G stage) =
      (calibratedSampleLaw source).map (calibratedRecoveredOutcome source nontrivial) := by
  let frame := proofFrame source
  exact scopedRoundsAt_body_law source nontrivial fits frame.cells frame.distinct frame.transport
    frame.separated frame.same frame.extension state normal admitted seeded

private lemma canonicalScope_guard_apart
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source) :
    let stage := actualScope (ofProblem source) G fits
    stage.one.key ∉ stage.inputs.order.storageKeys := by
  let geom := ofProblem source
  let stage := actualScope geom G fits
  let frame := proofFrame source
  have actual := scopedRoundsAt_borrowed_inputs geom G fits frame.cells frame.distinct
    frame.transport frame.same frame.extension
  change stage.inputs = _ at actual
  change stage.one.key ∉ stage.inputs.order.storageKeys
  rw [actual]
  exact (scopedRead_controls geom G fits frame.cells frame.distinct frame.transport frame.same
    frame.extension frame.separated (resultInputs geom G).order).2.1

private lemma canonicalScope_output_law (nontrivial : source.order ≠ 1)
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State (seedContext source) Reference (((ofProblem source).model G).HiddenState × H))
    (normal : state.IsNormalized)
    (admitted : PositiveStores state (fun store =>
      (actualScope (ofProblem source) G fits).inputs.Matches store source))
    (seeded : BasisSeeded.Holds (seedContext source).quantumLayout.zeroLabel state) :
    let stage := actualScope (ofProblem source) G fits
    programOutput (proofEnvironment source) state normal
      (fun store => store.read (.storage stage.output.toCStorageRef))
      (ScopedRounds.program (ofProblem source) G stage) =
      (calibratedSampleLaw source).map (calibratedRecoveredOutcome source nontrivial) := by
  let geom := ofProblem source
  let stage := actualScope geom G fits
  let guard := orderGuard stage.inputs stage.one stage.trivial
  let compared := guard.execute (proofEnvironment source) Reference state
  let body := ScopedRounds.body geom G stage
  let after := body.execute (proofEnvironment source) Reference compared
  let outer := (ScopedRounds.program geom G stage).execute (proofEnvironment source) Reference state
  let read : Store (seedContext source) → CShape.Value (.option (.unsignedWord
    (geom).phaseWidth)) :=
    fun store => store.read (.storage stage.output.toCStorageRef)
  obtain ⟨order, generator, target⟩ := scopedInputs_borrowed geom G fits (proofFrame source).cells
    (proofFrame source).distinct
    (proofFrame source).transport (proofFrame source).same (proofFrame source).extension
  have empty := canonicalScope_no_borrowed geom G (proofFrame source).extension
  have nextMatches := execute_keeps_matched_inputs stage.inputs source rfl guard (proofEnvironment
    source) order
    generator target empty Reference state admitted
  have nextSeed := orderGuard_seeded stage.inputs stage.one stage.trivial (proofEnvironment source)
    Reference
    state normal seeded
  have comparedNormal : compared.IsNormalized :=
    (guard.execute_mass (proofEnvironment source) Reference state).trans normal
  have afterNormal : after.IsNormalized :=
    (body.execute_mass (proofEnvironment source) Reference compared).trans comparedNormal
  have outerNormal : outer.IsNormalized :=
    ((ScopedRounds.program geom G stage).execute_mass (proofEnvironment source) Reference
      state).trans normal
  have observed := orderCase_nontrivial_observation stage.inputs stage.one stage.trivial
    (proofEnvironment source) stage.output body Reference state nontrivial
    (fun row live => (admitted row live).order_eq) (canonicalScope_guard_apart source fits) read
  exact (map_toPMF_of_observation outer after outerNormal afterNormal read read observed).trans
    (canonicalScope_body_law source nontrivial fits compared comparedNormal nextMatches nextSeed)

private lemma canonicalScope_orderOne_output_law (trivial : source.order = 1)
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State (seedContext source) Reference (((ofProblem source).model G).HiddenState × H))
    (normal : state.IsNormalized)
    (admitted : PositiveStores state (fun store =>
      (actualScope (ofProblem source) G fits).inputs.Matches store source)) :
    let stage := actualScope (ofProblem source) G fits
    programOutput (proofEnvironment source) state normal
      (fun store => store.read (.storage stage.output.toCStorageRef))
      (ScopedRounds.program (ofProblem source) G stage) =
      PMF.pure (.optionSome (CShape.wordOfNat (OrderPreparation.width source) 0)) := by
  let geom := ofProblem source
  let stage := actualScope geom G fits
  let code := ScopedRounds.program geom G stage
  let finished := code.execute (proofEnvironment source) Reference state
  let read : Store (seedContext source) → CShape.Value (.option (.unsignedWord
    (geom).phaseWidth)) :=
    fun store => store.read (.storage stage.output.toCStorageRef)
  let zero := CShape.Value.optionSome (CShape.wordOfNat (geom).phaseWidth 0)
  have observed := orderCase_one_observation stage.inputs stage.one stage.trivial
    (proofEnvironment source) stage.output (ScopedRounds.body geom G stage) Reference state
    (fun row positive => (admitted row positive).order_eq.trans trivial)
    (canonicalScope_guard_apart source fits)
  have finishedNormal := (code.execute_mass (proofEnvironment source) Reference state).trans normal
  have distribution := map_toPMF_of_observation finished state finishedNormal normal
    read (fun _ => zero) observed
  exact distribution.trans (PMF.map_const _ _)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
