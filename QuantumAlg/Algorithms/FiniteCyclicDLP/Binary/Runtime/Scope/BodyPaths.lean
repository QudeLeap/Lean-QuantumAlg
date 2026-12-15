/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Paths
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Path.Composition
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Program.ControlResources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.GroupBudget
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Counts
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Time

/-! # The same original coordinates on the actual body path and paid sample count -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines RetryController
open Geometry (ofProblem)

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)

private structure NativePathEnvelope {pre post : RuntimeCtx .quantum}
    (code : Circuit (bodyPathModel source) pre post) (path : code.Path)
    (used attempts duration : Nat) : Prop where
  query : ResourcePool.count (.oracle (model := bodyPathModel source) .ux)
    (code.resourcePool path) = used
  cnot : ResourcePool.count (.gate (model := bodyPathModel source) .cnot) (code.resourcePool path) ≤
    used * originalCnotRound source
  single : ResourcePool.count (.gate (model := bodyPathModel source) .singleQubit)
    (code.resourcePool path) ≤
    used * originalSingleRound source
  group (coordinate : ClassicalFiniteGroupOracle.Coordinate) :
    ResourcePool.count (.classicalQuery (model := bodyPathModel source) coordinate)
      (code.resourcePool path) ≤
      attempts * groupServiceCallsPerAttempt (OrderPreparation.width source) coordinate
  time : code.quantumTime path ≤ duration

private lemma NativePathEnvelope.seq {pre mid post : RuntimeCtx .quantum}
    {first : Circuit (bodyPathModel source) pre mid}
    {second : Circuit (bodyPathModel source) mid post}
    {path : (first.seq second).Path} {left right leftGroup rightGroup leftTime rightTime : Nat}
    (a : NativePathEnvelope source first path.1 left leftGroup leftTime)
    (b : NativePathEnvelope source second path.2 right rightGroup rightTime) :
    NativePathEnvelope source (first.seq second) path (left + right) (leftGroup + rightGroup)
      (leftTime + rightTime) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (Circuit.resourcePool_count_seq first second (.oracle .ux) path).trans
      (congrArg₂ Nat.add a.query b.query)
  · rw [Circuit.resourcePool_count_seq first second (.gate .cnot) path, Nat.add_mul]
    exact Nat.add_le_add a.cnot b.cnot
  · rw [Circuit.resourcePool_count_seq first second (.gate .singleQubit) path, Nat.add_mul]
    exact Nat.add_le_add a.single b.single
  · intro coordinate
    rw [Circuit.resourcePool_count_seq first second (.classicalQuery coordinate) path, Nat.add_mul]
    exact Nat.add_le_add (a.group coordinate) (b.group coordinate)
  · rcases path with ⟨firstPath, secondPath⟩
    rw [Circuit.quantumTime_seq]
    exact Nat.add_le_add a.time b.time

private lemma NativePathEnvelope.zero {pre post : RuntimeCtx .quantum}
    (code : Circuit (bodyPathModel source) pre post) (path : code.Path)
    (query : ResourcePool.count (.oracle (model := bodyPathModel source) .ux)
      (code.resourcePool path) = 0)
    (cnot : ResourcePool.count (.gate (model := bodyPathModel source) .cnot)
      (code.resourcePool path) = 0)
    (single : ResourcePool.count (.gate (model := bodyPathModel source) .singleQubit)
      (code.resourcePool path) = 0)
    (group : ∀ coordinate,
      ResourcePool.count (.classicalQuery (model := bodyPathModel source) coordinate)
        (code.resourcePool path) = 0)
    (time : code.quantumTime path = 0) : NativePathEnvelope source code path 0 0 0 := by
  refine ⟨query, ?_, ?_, ?_, time.le⟩
  · rw [cnot]
    exact Nat.zero_le _
  · rw [single]
    exact Nat.zero_le _
  · intro coordinate
    rw [group coordinate]
    exact Nat.zero_le _

private lemma calibration_native_bounds {ctx : RuntimeCtx .quantum}
    (inputs : Inputs (ofProblem source) G ctx)
    (frame : RetryController.Frame ctx (groupWidth source) (OrderPreparation.width source))
    (path : (RetryController.into (model := bodyPathModel source) inputs.order frame).Path) :
    NativePathEnvelope source
      (RetryController.into (model := bodyPathModel source) inputs.order frame)
      path 0 0 0 :=
  NativePathEnvelope.zero source
    (RetryController.into (model := bodyPathModel source) inputs.order frame) path
    (calibration_count_zero inputs frame (.oracle .ux) (fun _ opposite => by cases opposite) path)
    (calibration_count_zero inputs frame (.gate .cnot) (fun _ opposite => by cases opposite) path)
    (calibration_count_zero inputs frame (.gate .singleQubit)
      (fun _ opposite => by cases opposite) path)
    (fun coordinate => calibration_count_zero inputs frame (.classicalQuery coordinate)
      (fun _ opposite => by cases opposite) path)
    (RetryController.into_quantumTime (model := bodyPathModel source) (ctx := ctx)
      inputs.order frame path)

private abbrev calibratedEnvelope {inner : RuntimeCtx .quantum}
    (code : Circuit (bodyPathModel source) inner inner) (path : code.Path) (attempts : Nat) :=
  NativePathEnvelope source code path (calibratedCount source) attempts
    (calibratedCount source * originalTimeRound source)

private lemma samplingEnvelope_of_bounds {inner : RuntimeCtx .quantum}
    (code : Circuit (bodyPathModel source) inner inner)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State inner Reference ((bodyPathModel source).HiddenState × H))
    (bounds : PositivePath code (proofEnvironment source) state (SamplingNativeBounds source code))
    (quiet : ∀ path coordinate,
      ResourcePool.count (.classicalQuery (model := bodyPathModel source) coordinate)
        (code.resourcePool path) = 0) :
    PositivePath code (proofEnvironment source) state (fun path =>
      calibratedEnvelope source code path 0) := by
  intro row live
  have costs := bounds row live
  exact ⟨costs.query, costs.cnot, costs.single,
    (fun coordinate => (quiet row.2.2.2 coordinate).le.trans (Nat.zero_le _)), costs.time⟩

private lemma recoveryEnvelope {inner : RuntimeCtx .quantum} {width slots : Nat}
    (nontrivial : source.order ≠ 1) (inputs : Inputs (ofProblem source) G inner)
    (reads : RetryReads inner width)
    (samples : Fin slots → CInputRef inner (sampleShape (ofProblem source)))
    (output : CWriteRef inner (.option (.unsignedWord (OrderPreparation.width source))))
    (within : calibratedCount source ≤ slots) (fits : slots ≤ 2 ^ width)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State inner Reference ((bodyPathModel source).HiddenState × H))
    (paid : fixedCount (model := bodyPathModel source) reads state (calibratedCount source)) :
    let code := recover inputs reads slots samples output
    PositivePath code (proofEnvironment source) state (fun path =>
      NativePathEnvelope source code path 0 (calibratedCount source) 0) := by
  let paidRounds := calibratedCount source
  dsimp only
  let code := recover inputs reads slots samples output
  let quantum := (proofEnvironment source).quantum
  have environment : recoveryEnvironmentAt quantum = (proofEnvironment source) := rfl
  have actual (coordinate : ClassicalFiniteGroupOracle.Coordinate) :
      PositivePath code (proofEnvironment source) state (fun path =>
        ResourcePool.count (.classicalQuery (model := bodyPathModel source) coordinate)
          (code.resourcePool path) ≤
          paidRounds * groupServiceCallsPerAttempt (OrderPreparation.width source) coordinate) := by
    rw [← environment]
    exact recover_supported_group_service_le source nontrivial coordinate inputs reads samples
      output paidRounds within fits quantum state paid
  intro row live
  let path := row.2.2.2
  have absent (event : Resource.Event (bodyPathModel source))
      (off : ∀ label, .classicalOperation label ≠ event)
      (serviceOff : ∀ label, .classicalQuery label ≠ event) :
      ResourcePool.count event (code.resourcePool path) = 0 :=
    recover_nonclassical_count_zero inputs reads slots samples output event off serviceOff path
  refine ⟨absent (.oracle .ux) (fun _ opposite => by cases opposite)
    (fun _ opposite => by cases opposite), ?_, ?_, (fun coordinate => actual coordinate row live),
    (recover_quantumTime inputs reads slots samples output path).le⟩
  · rw [absent (.gate .cnot) (fun _ opposite => by cases opposite)
      (fun _ opposite => by cases opposite)]
    exact Nat.zero_le _
  · rw [absent (.gate .singleQubit) (fun _ opposite => by cases opposite)
      (fun _ opposite => by cases opposite)]
    exact Nat.zero_le _

private lemma sequenceEnvelope {pre mid post : RuntimeCtx .quantum}
    (first : Circuit (bodyPathModel source) pre mid)
    (last : Circuit (bodyPathModel source) mid post)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State pre Reference ((bodyPathModel source).HiddenState × H))
    {x y j k a b : Nat}
    (prior : PositivePath first (proofEnvironment source) state (fun path =>
      NativePathEnvelope source first path x j a))
    (after : PositivePath last (proofEnvironment source)
      (first.execute (proofEnvironment source) Reference state) (fun path =>
        NativePathEnvelope source last path y k b)) :
    PositivePath (first.seq last) (proofEnvironment source) state (fun path =>
      NativePathEnvelope source (first.seq last) path (x + y) (j + k) (a + b)) := by
  intro row live
  obtain ⟨left, right⟩ := positivePath_sequence first last (proofEnvironment source) Reference state
    _ _ prior after row live
  exact NativePathEnvelope.seq source left right

private lemma bodyEnvelope_of_parts {inner : RuntimeCtx .quantum}
    (stage : ScopedRounds (ofProblem source) G inner) {Reference : Register} {H : Type} [Fintype H]
    (state : State inner Reference ((bodyPathModel source).HiddenState × H))
    (ready : let calibration :=
        RetryController.into (model := bodyPathModel source) stage.inputs.order stage.retry
      SamplingReadyAt source stage (calibration.execute (proofEnvironment source) Reference state))
    (next : SamplingAdmissionAt source stage)
    (sampled : let calibration :=
        RetryController.into (model := bodyPathModel source) stage.inputs.order stage.retry
      let code := scopedSamplingAt source stage
      PositivePath code (proofEnvironment source)
        (calibration.execute (proofEnvironment source) Reference state) (fun path =>
          calibratedEnvelope source code path 0))
    (nontrivial : source.order ≠ 1) :
    let code := ScopedRounds.body (ofProblem source) G stage
    PositivePath code (proofEnvironment source) state (fun path =>
      calibratedEnvelope source code path (calibratedCount source))
      := by
  let geom := ofProblem source
  let calibration := RetryController.into (model := bodyPathModel source)
    stage.inputs.order stage.retry
  let sample := scopedSamplingAt source stage
  let recovery := recover stage.inputs stage.reads (capacity geom) stage.samples stage.output
  let calibrated := calibration.execute (proofEnvironment source) Reference state
  let after := sample.execute (proofEnvironment source) Reference calibrated
  have retained : SamplingReadyAt source stage after :=
    selectedSampling_keepsReady (G := G) (geometry := geom) (N := source.order)
      (count := calibratedCount source) stage.inputs.order stage.reads (proofEnvironment source)
      (capacity geom) Fin.val (scopedRoundAt source stage)
      (fun slot Ref H finite started prior => (next.slot slot Ref started prior.countValue
        prior).2) Reference calibrated ready
  have recovered := recoveryEnvelope source nontrivial stage.inputs stage.reads stage.samples
    stage.output next.countFits next.representable after retained.countValue
  have tail := sequenceEnvelope source sample recovery calibrated sampled recovered
  have start : PositivePath calibration (proofEnvironment source) state (fun path =>
      NativePathEnvelope source calibration path 0 0 0) :=
    fun row _ => calibration_native_bounds source stage.inputs stage.retry row.2.2.2
  have all := sequenceEnvelope source calibration (sample.seq recovery) state start tail
  have program : ScopedRounds.body geom G stage = calibration.seq (sample.seq recovery) := by
    unfold ScopedRounds.body roundsWithPreparation
    rfl
  dsimp only
  rw [program]
  simpa only [Nat.zero_add, Nat.add_zero] using all

private lemma canonicalSampling_envelope (nontrivial : source.order ≠ 1)
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    (within : source.order < 2 ^ (groupWidth source + 1))
    {Reference : Register} {H : Type} [Fintype H]
    (state : State (seedContext source) Reference ((bodyPathModel source).HiddenState × H))
    (ready : SamplingReadyAt source (actualScope (ofProblem source) G fits) state) :
    let code := scopedSamplingAt source (actualScope (ofProblem source) G fits)
    PositivePath code (proofEnvironment source) state (fun path =>
      calibratedEnvelope source code path 0) := by
  let code := scopedSamplingAt source (actualScope (ofProblem source) G fits)
  have native : PositivePath code (proofEnvironment source) state
      (SamplingNativeBounds source code) :=
    canonicalSampling_native_paths source nontrivial fits within state ready
  exact samplingEnvelope_of_bounds source code state native
    (fun path coordinate => canonicalSampling_classicalQuery_zero source fits coordinate path)

/-- Calibration, physical sampling, and group checking are paid on their same actual path. -/
lemma canonicalBody_native_paths (nontrivial : source.order ≠ 1)
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    (within : source.order < 2 ^ (groupWidth source + 1))
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (seedContext source) Reference ((bodyPathModel source).HiddenState × History))
    (normal : state.IsNormalized)
    (admitted : PositiveStores state (fun store =>
      (actualScope (ofProblem source) G fits).inputs.Matches store source))
    (seeded : BasisSeeded.Holds (seedContext source).quantumLayout.zeroLabel state) :
    let stage := actualScope (ofProblem source) G fits
    let code := ScopedRounds.body (ofProblem source) G stage
    PositivePath code (proofEnvironment source) state (fun path =>
      calibratedEnvelope source code path (calibratedCount source))
      := by
  let stage := actualScope (ofProblem source) G fits
  let calibration := RetryController.into (model := bodyPathModel source)
    stage.inputs.order stage.retry
  let calibrated := calibration.execute (proofEnvironment source) Reference state
  have ready : SamplingReadyAt source stage calibrated :=
    canonicalScope_calibrated_ready source nontrivial fits state normal admitted seeded
  have admission : SamplingAdmissionAt source stage :=
    samplingPathClosure source nontrivial fits within
  exact bodyEnvelope_of_parts source stage state ready admission
    (canonicalSampling_envelope source nontrivial fits within calibrated ready) nontrivial

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
