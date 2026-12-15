/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Path.Admission
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.PositivePath

/-! # Positive canonical sampling records pay their actual selected queries and gates -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace RetryController
open Geometry (ofProblem)

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)

private abbrev bodyPathModel : ExecutionModel := (ofProblem source).model G

private abbrev originalTimeRound : Nat :=
  nativeTimeRound (groupWidth source) (OrderPreparation.width source)

private def scopedSamplingAt {inner : RuntimeCtx .quantum}
    (stage : ScopedRounds (ofProblem source) G inner) :
    Circuit (bodyPathModel source) inner inner :=
  selectedSampling stage.reads (capacity (ofProblem source)) Fin.val (scopedRoundAt source stage)

private structure SamplingLedger {inner : RuntimeCtx .quantum}
    (code : Circuit (bodyPathModel source) inner inner)
    (path : code.Path) (used cnotCost singleCost duration : Nat) : Prop where
  query : ResourcePool.count (.oracle (model := bodyPathModel source) .ux)
    (code.resourcePool path) = used
  cnot : ResourcePool.count (.gate (model := bodyPathModel source) .cnot)
    (code.resourcePool path) ≤ used * cnotCost
  single : ResourcePool.count (.gate (model := bodyPathModel source) .singleQubit)
    (code.resourcePool path) ≤
    used * singleCost
  time : code.quantumTime path ≤ used * duration

private abbrev SamplingNativeBounds {inner : RuntimeCtx .quantum}
    (code : Circuit (bodyPathModel source) inner inner)
    (path : code.Path) : Prop :=
  SamplingLedger source code path (calibratedCount source) (originalCnotRound source)
    (originalSingleRound source) (originalTimeRound source)

private abbrev SamplingReadyAt {inner : RuntimeCtx .quantum}
    (stage : ScopedRounds (ofProblem source) G inner)
    {Ref : Register} {History : Type} [Fintype History]
    (state : State inner Ref ((bodyPathModel source).HiddenState × History)) : Prop :=
  SamplingReady source stage.inputs.order stage.reads (calibratedCount source) state

private abbrev SamplingAdmissionAt {inner : RuntimeCtx .quantum}
    (stage : ScopedRounds (ofProblem source) G inner)
    : Prop :=
  SamplingPathAdmission stage.reads (proofEnvironment source) (scopedRoundAt source stage)
    (calibratedCount source)
    (@SamplingReadyAt _ _ _ source inner stage)

private lemma sampling_native_from_rounds {inner : RuntimeCtx .quantum}
    {countWidth slots used : Nat} (reads : RetryReads inner countWidth)
    (rounds : Fin slots → Circuit (bodyPathModel source) inner inner)
    (Ready : ∀ {Ref : Register} {History : Type} [Fintype History],
      State inner Ref ((bodyPathModel source).HiddenState × History) → Prop)
    (admission : SamplingPathAdmission reads (proofEnvironment source) rounds used @Ready)
    (cnotCost singleCost duration : Nat)
    (one : ∀ slot path, ResourcePool.count (.oracle (model := bodyPathModel source) .ux)
      ((rounds slot).resourcePool path) = 1)
    (cnot : ∀ slot, SupportedCharge reads (proofEnvironment source)
      (countCharge (.gate (model := bodyPathModel source) .cnot)) cnotCost @Ready (rounds slot))
    (single : ∀ slot, SupportedCharge reads (proofEnvironment source)
      (countCharge (.gate (model := bodyPathModel source) .singleQubit))
      singleCost @Ready (rounds slot))
    (time : ∀ slot, SupportedCharge reads (proofEnvironment source) timeCharge duration @Ready
      (rounds slot))
    {Reference : Register} {H : Type} [Fintype H]
    (state : State inner Reference ((bodyPathModel source).HiddenState × H))
    (fixed : fixedCount (model := bodyPathModel source) reads state used) (ready : Ready state) :
    let code := selectedSampling reads slots Fin.val rounds
    PositivePath code (proofEnvironment source) state
      (fun path => SamplingLedger source code path used cnotCost singleCost duration) := by
  let m := bodyPathModel source
  dsimp only
  intro row live
  have queries := selectedSampling_count_eq (model := m) (ctx := inner) reads slots Fin.val rounds
    (.oracle (model := m) .ux) (fun _ incompatible => by cases incompatible) one row.2.2.2
  have slotsUsed := selectedSampling_exact_paid_count (model := m) (ctx := inner) reads
    (proofEnvironment source) rounds used @Ready admission Reference state fixed ready row live
  exact ⟨queries.trans slotsUsed,
    selectedSampling_paid_event_bound (model := m) (ctx := inner) reads (proofEnvironment source)
      rounds used @Ready admission Reference state fixed ready (.gate .cnot)
      (fun _ incompatible => by cases incompatible) cnotCost cnot row live,
    selectedSampling_paid_event_bound (model := m) (ctx := inner) reads (proofEnvironment source)
      rounds used @Ready admission Reference state fixed ready (.gate .singleQubit)
      (fun _ incompatible => by cases incompatible) singleCost single row live,
    selectedSampling_paid_time_bound (model := m) (ctx := inner) reads (proofEnvironment source)
      rounds used @Ready admission Reference state fixed ready duration time row live⟩

private lemma scopedRound_cnot {inner : RuntimeCtx .quantum}
    (stage : ScopedRounds (ofProblem source) G inner)
    (prepared : SupportedPreparationResources (proofEnvironment source) stage.inputs.order
      source.order_pos (Transport.id inner) stage.preparation)
    (slot : Fin (capacity (ofProblem source))) :
    SupportedCharge stage.reads (proofEnvironment source)
      (countCharge (.gate (model := bodyPathModel source) .cnot)) (originalCnotRound source)
      (@SamplingReadyAt _ _ _ source inner stage) (scopedRoundAt source stage slot) := by
  intro Ref History finite before _ _ ready row live
  let observations := List.ofFn (stage.readouts slot)
  have gateCount := round_cnot_exact stage.preparation stage.same stage.qubits
    observations stage.reset row.2.2.2
  have preparation := (round_supported_preparation stage.preparation stage.same stage.qubits
    observations stage.reset (proofEnvironment source) source.order_pos stage.inputs.order
    prepared Ref before ready.orderValue row live).2.1
  rw [preparation] at gateCount
  exact gateCount.le

private lemma scopedRound_single {inner : RuntimeCtx .quantum}
    (stage : ScopedRounds (ofProblem source) G inner)
    (prepared : SupportedPreparationResources (proofEnvironment source) stage.inputs.order
      source.order_pos (Transport.id inner) stage.preparation)
    (slot : Fin (capacity (ofProblem source))) :
    SupportedCharge stage.reads (proofEnvironment source)
      (countCharge (.gate (model := bodyPathModel source) .singleQubit))
      (originalSingleRound source)
      (@SamplingReadyAt _ _ _ source inner stage) (scopedRoundAt source stage slot) := by
  intro Ref History finite before _ _ ready row live
  let observations := List.ofFn (stage.readouts slot)
  have resident := resident_qubitCount (ofProblem source) stage.same
  have gateCount := round_single_original_le stage.preparation stage.same stage.qubits
    observations stage.reset resident row.2.2.2
  have preparation := (round_supported_preparation stage.preparation stage.same stage.qubits
    observations stage.reset (proofEnvironment source) source.order_pos stage.inputs.order
    prepared Ref before ready.orderValue row live).1
  rw [preparation] at gateCount
  exact gateCount

private lemma scopedRound_time {inner : RuntimeCtx .quantum}
    (stage : ScopedRounds (ofProblem source) G inner)
    (prepared : SupportedPreparationResources (proofEnvironment source) stage.inputs.order
      source.order_pos (Transport.id inner) stage.preparation)
    (slot : Fin (capacity (ofProblem source))) :
    SupportedCharge stage.reads (proofEnvironment source) timeCharge (originalTimeRound source)
      (@SamplingReadyAt _ _ _ source inner stage) (scopedRoundAt source stage slot) := by
  intro Ref History finite before _ _ ready row live
  let observations := List.ofFn (stage.readouts slot)
  have preparation := (round_supported_preparation stage.preparation stage.same stage.qubits
    observations stage.reset (proofEnvironment source) source.order_pos stage.inputs.order
    prepared Ref before ready.orderValue row live).2.2
  have duration := roundWithPreparation_quantumTime_le stage.preparation stage.same stage.qubits
    observations stage.reset row.2.2.2
  have resident := resident_qubitCount (ofProblem source) stage.same
  dsimp only [observations] at duration
  rw [List.length_ofFn] at duration
  have resetTime := congrArg (2 * ·) resident
  exact duration.trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add preparation le_rfl) le_rfl) le_rfl) resetTime.le)

private lemma scopedSampling_native_bounds {inner : RuntimeCtx .quantum}
    (stage : ScopedRounds (ofProblem source) G inner)
    (admission : SamplingAdmissionAt source stage)
    (prepared : SupportedPreparationResources (proofEnvironment source) stage.inputs.order
      source.order_pos (Transport.id inner) stage.preparation)
    (queryFree : zeroPreparationQuery (ofProblem source) G stage.preparation)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State inner Reference ((bodyPathModel source).HiddenState × H))
    (ready : SamplingReadyAt source stage state) :
    PositivePath (scopedSamplingAt source stage) (proofEnvironment source) state
      (SamplingNativeBounds source (scopedSamplingAt source stage)) := by
  let round := scopedRoundAt source stage
  have one (slot : Fin (capacity (ofProblem source))) (path : (round slot).Path) :
      ResourcePool.count (.oracle (model := bodyPathModel source) .ux)
        ((round slot).resourcePool path) = 1 :=
    round_query_count stage.preparation stage.same stage.qubits (List.ofFn (stage.readouts slot))
      stage.reset path (queryFree path.1.1)
  exact sampling_native_from_rounds source stage.reads round
    (@SamplingReadyAt _ _ _ source inner stage) admission
    (originalCnotRound source) (originalSingleRound source) (originalTimeRound source)
    one (scopedRound_cnot source stage prepared) (scopedRound_single source stage prepared)
    (scopedRound_time source stage prepared) state ready.countValue ready

/-- Every positive path of the actual physical loop has its paid count and native costs. -/
lemma canonicalSampling_native_paths (nontrivial : source.order ≠ 1)
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    (within : source.order < 2 ^ (groupWidth source + 1))
    {Reference : Register} {H : Type} [Fintype H]
    (state : State (seedContext source) Reference ((bodyPathModel source).HiddenState × H))
    (ready : SamplingReady source (actualScope (ofProblem source) G fits).inputs.order
      (actualScope (ofProblem source) G fits).reads (calibratedCount source) state) :
    let code := scopedSamplingAt source (actualScope (ofProblem source) G fits)
    PositivePath code (proofEnvironment source) state (SamplingNativeBounds source code) := by
  obtain ⟨prepared, queryFree⟩ := canonicalSupportedPrep source fits within
  exact scopedSampling_native_bounds source (actualScope (ofProblem source) G fits)
    (samplingPathClosure source nontrivial fits within) prepared queryFree state ready

private lemma canonicalSampling_classicalQuery_zero
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    (coordinate : (bodyPathModel source).classicalOracles.Coordinate) :
    let stage := actualScope (ofProblem source) G fits
    let round := scopedPhysicalRounds source fits
    let code := selectedSampling stage.reads (capacity (ofProblem source)) Fin.val round
    ∀ path : code.Path,
      ResourcePool.count (.classicalQuery (model := bodyPathModel source) coordinate)
        (code.resourcePool path) = 0 := by
  let geom := ofProblem source
  let stage := actualScope geom G fits
  let layout := (actualScopeFrame geom G).2
  let kept := RetainedCells.entryPrefix (measured geom G) (resultShapes geom) ++
    readoutPrefix geom G (capacity geom)
  let prior := ownedWorkspacePrefix layout.extension ++ kept
  let after := (inputContext geom G).entries
  have owned : (seedContext source).entries = prior ++ .ownedLayout ⟨3⟩ geom.layout :: after :=
    layout.extension.preservesEntry _ _ _ (result_entries geom G)
  let round := scopedPhysicalRounds source fits
  let event : Resource.Event (bodyPathModel source) := .classicalQuery coordinate
  have noService (slot : Fin (capacity geom)) (path : (round slot).Path) :
      ResourcePool.count event ((round slot).resourcePool path) ≤ 0 :=
    (round_classicalQuery_zero stage.preparation stage.same stage.qubits
      (List.ofFn (stage.readouts slot)) stage.reset coordinate path
      (prepareOwned_classicalQuery_zero geom G prior after ⟨3⟩ owned
        stage.inputs.order fits coordinate path.1.1)).le
  dsimp only
  intro path
  have outside : ∀ coordinate, .classicalOperation coordinate ≠ event := by
    intro coordinate
    simp [event]
  apply Nat.eq_zero_of_le_zero
  simpa only [Nat.mul_zero] using selectedSampling_nonclassical_count_le stage.reads
    (capacity geom) Fin.val round event outside 0 noService path

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
