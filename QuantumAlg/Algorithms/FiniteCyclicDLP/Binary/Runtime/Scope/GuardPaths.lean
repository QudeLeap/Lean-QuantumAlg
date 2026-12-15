/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.BodyPaths

/-! # Supported full order dispatch uses the real order-one or calibrated arm -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines RetryController
open Geometry (ofProblem)

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)

private def executedCount : Nat := if source.order = 1 then 0 else calibratedCount source

private lemma orderGuard_quantumTime_zero {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (inputs : Inputs geometry G ctx)
    (one : CWriteRef ctx (.unsignedWord (geometry.orderWidth + 1))) (flag : CWriteRef ctx .bit)
    (path : (orderGuard inputs one flag).Path) :
    (orderGuard inputs one flag).quantumTime path = 0 := by
  change (orderGuard inputs one flag).depth Resource.Event.quantumDuration path = 0
  exact orderGuard_depth_zero inputs one flag Resource.Event.quantumDuration (fun _ => rfl) path

private lemma guard_path_limits {ctx : RuntimeCtx .quantum}
    (inputs : Inputs (ofProblem source) G ctx)
    (one : CWriteRef ctx (.unsignedWord (groupWidth source + 1))) (flag : CWriteRef ctx .bit)
    (path : (orderGuard inputs one flag).Path) :
    NativePathEnvelope source (orderGuard inputs one flag) path 0 0 0 := by
  let code := orderGuard inputs one flag
  let runtimeModel := bodyPathModel source
  have absent (event : Resource.Event runtimeModel)
      (notWord : ∀ coord, .classicalOperation coord ≠ event) :
      ResourcePool.count event (code.resourcePool path) = 0 :=
    orderGuard_count_zero inputs one flag event notWord path
  exact NativePathEnvelope.zero source code path
    (absent (.oracle .ux) (fun _ impossible => by cases impossible))
    (absent (.gate .cnot) (fun _ impossible => by cases impossible))
    (absent (.gate .singleQubit) (fun _ impossible => by cases impossible))
    (fun coordinate => absent (.classicalQuery coordinate)
      (fun _ impossible => by cases impossible))
    (orderGuard_quantumTime_zero inputs one flag path)

private lemma trivial_path_limits {ctx : RuntimeCtx .quantum}
    (output : CWriteRef ctx (.option (.unsignedWord (OrderPreparation.width source))))
    (path : (FiniteCyclicDLP.Trivial.Native.zeroInto (model :=
      bodyPathModel source) output).Path) :
    NativePathEnvelope source
      (FiniteCyclicDLP.Trivial.Native.zeroInto (model := bodyPathModel source) output)
      path 0 0 0 := by
  let runtimeModel := bodyPathModel source
  let code := FiniteCyclicDLP.Trivial.Native.zeroInto (model := runtimeModel) output
  have quiet : code.quantumTime path = 0 := by
    change code.depth Resource.Event.quantumDuration path = 0
    rw [FiniteCyclicDLP.Trivial.Native.zeroInto_durationDepth]
    simp
  have absent (event : Resource.Event runtimeModel)
      (notWord : ∀ coord, .classicalOperation coord ≠ event) :
      ResourcePool.count event (code.resourcePool path) = 0 :=
    trivial_count_zero (geometry := (ofProblem source)) (G := G) output event notWord path
  exact NativePathEnvelope.zero source code path
    (absent (.oracle .ux) (fun _ impossible => by cases impossible))
    (absent (.gate .cnot) (fun _ impossible => by cases impossible))
    (absent (.gate .singleQubit) (fun _ impossible => by cases impossible))
    (fun coordinate => absent (.classicalQuery coordinate)
      (fun _ impossible => by cases impossible))
    quiet

private lemma envelope_ifBit_true {ctx : RuntimeCtx .quantum}
    (input : CInputRef ctx .bit) (yes no : Circuit (bodyPathModel source) ctx ctx)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State ctx Reference ((bodyPathModel source).HiddenState × H))
    (choose : ∀ row, 0 < (state.block row).mass → (row.1.read input).toBool = true)
    {used attempts time : Nat}
    (limits : PositivePath yes (proofEnvironment source) state (fun path =>
      NativePathEnvelope source yes path used attempts time)) :
    let code := Circuit.ifBit input yes no
    PositivePath code (proofEnvironment source) state (fun path =>
      NativePathEnvelope source code path used attempts time) := by
  dsimp only
  have selected := positivePath_ifBit_true input yes no (proofEnvironment source) Reference state
    choose _ limits
  intro row live
  have followed := selected row live
  generalize row.2.2.2 = path at followed ⊢
  cases path with
  | inl path =>
    have native : NativePathEnvelope source yes path used attempts time := followed
    exact ⟨native.query, native.cnot, native.single, native.group, native.time⟩
  | inr _ => exact False.elim followed

private lemma envelope_ifBit_false {ctx : RuntimeCtx .quantum}
    (input : CInputRef ctx .bit) (yes no : Circuit (bodyPathModel source) ctx ctx)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State ctx Reference ((bodyPathModel source).HiddenState × H))
    (choose : ∀ row, 0 < (state.block row).mass → (row.1.read input).toBool = false)
    {used attempts time : Nat}
    (limits : PositivePath no (proofEnvironment source) state (fun path =>
      NativePathEnvelope source no path used attempts time)) :
    let code := Circuit.ifBit input yes no
    PositivePath code (proofEnvironment source) state (fun path =>
      NativePathEnvelope source code path used attempts time) := by
  dsimp only
  have selected := positivePath_ifBit_false input yes no (proofEnvironment source) Reference state
    choose _ limits
  intro row live
  have followed := selected row live
  generalize row.2.2.2 = path at followed ⊢
  cases path with
  | inl _ => exact False.elim followed
  | inr path =>
    have native : NativePathEnvelope source no path used attempts time := followed
    exact ⟨native.query, native.cnot, native.single, native.group, native.time⟩

/-- The actual guard spends no original coordinate and carries only the executed arm. -/
lemma canonicalScope_native_paths
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    (within : source.order < 2 ^ (groupWidth source + 1))
    {Reference : Register} {H : Type} [Fintype H]
    (state : State (seedContext source) Reference ((bodyPathModel source).HiddenState × H))
    (normal : state.IsNormalized)
    (admitted : PositiveStores state (fun store =>
      (actualScope (ofProblem source) G fits).inputs.Matches store source))
    (seeded : BasisSeeded.Holds (seedContext source).quantumLayout.zeroLabel state) :
    let stage := actualScope (ofProblem source) G fits
    let code := ScopedRounds.program (ofProblem source) G stage
    PositivePath code (proofEnvironment source) state (fun path => NativePathEnvelope source code
      path
      (executedCount source) (executedCount source)
      (executedCount source * originalTimeRound source)) := by
  let geom := ofProblem source
  let stage := actualScope geom G fits
  let guard := orderGuard stage.inputs stage.one stage.trivial
  let branchRead : CInputRef (seedContext source) .bit := .storage stage.trivial.toCStorageRef
  let yes := FiniteCyclicDLP.Trivial.Native.zeroInto (model := bodyPathModel source) stage.output
  let no := ScopedRounds.body geom G stage
  let arms := Circuit.ifBit branchRead yes no
  let compared := guard.execute (proofEnvironment source) Reference state
  have sameInputs := scopedRoundsAt_borrowed_inputs geom G fits (proofFrame source).cells
    (proofFrame source).distinct
    (proofFrame source).transport (proofFrame source).same (proofFrame source).extension
  have apart : stage.one.key ∉ stage.inputs.order.storageKeys := by
    change stage.inputs = _ at sameInputs
    rw [sameInputs]
    exact (scopedRead_controls geom G fits (proofFrame source).cells (proofFrame source).distinct
      (proofFrame source).transport
      (proofFrame source).same (proofFrame source).extension (proofFrame source).separated
        (resultInputs geom G).order).2.1
  have choice := orderGuard_supported stage.inputs stage.one stage.trivial (proofEnvironment
    source) Reference state
    (fun row live => (admitted row live).order_eq) apart
  let ArmBound := fun path : arms.Path => NativePathEnvelope source arms path
    (executedCount source) (executedCount source)
    (executedCount source * originalTimeRound source)
  have branch : PositivePath arms (proofEnvironment source) compared ArmBound := by
    by_cases one : source.order = 1
    · have selected := envelope_ifBit_true source branchRead yes no compared
        (fun row live => (choice row live).trans (decide_eq_true one))
        (used := 0) (attempts := 0) (time := 0)
        (fun row _ => trivial_path_limits source stage.output row.2.2.2)
      simpa only [ArmBound, executedCount, one, ite_true, Nat.zero_mul] using selected
    · obtain ⟨order, generator, target⟩ := scopedInputs_borrowed geom G fits (proofFrame
      source).cells
        (proofFrame source).distinct (proofFrame source).transport (proofFrame source).same
          (proofFrame source).extension
      have empty := canonicalScope_no_borrowed geom G (proofFrame source).extension
      have next := execute_keeps_matched_inputs stage.inputs source rfl guard (proofEnvironment
        source) order
        generator target empty Reference state admitted
      have ready := orderGuard_seeded stage.inputs stage.one stage.trivial (proofEnvironment
        source) Reference state
        normal seeded
      have comparedNormal : compared.IsNormalized := (guard.execute_mass (proofEnvironment source)
        Reference state).trans
        normal
      have selected := envelope_ifBit_false source branchRead yes no compared
        (fun row live => (choice row live).trans (decide_eq_false one))
        (canonicalBody_native_paths source one fits within compared comparedNormal next ready)
      simpa only [ArmBound, executedCount, one, ite_false] using selected
  have program : ScopedRounds.program geom G stage = guard.seq arms := by
    unfold ScopedRounds.program orderCase
    rfl
  have sequential := sequenceEnvelope source guard arms state
    (x := 0) (j := 0) (a := 0)
    (fun row _ => guard_path_limits source stage.inputs stage.one stage.trivial row.2.2.2) branch
  dsimp only
  rw [program]
  simpa only [Nat.zero_add] using sequential

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
