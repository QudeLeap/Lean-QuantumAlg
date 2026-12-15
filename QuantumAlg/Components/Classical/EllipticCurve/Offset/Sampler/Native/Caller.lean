/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Sampler.Native.Store
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Kernel
import all QuantumAlg.Core.Execution.Retained.Composition

/-!
# Actual released and retained offset sampling on arbitrary joint input states

The existing allocator supplies all four work-cell separations. Its actual
stochastic record releases those cells separately for each real random outcome.
The retained wrapper then writes only its genuinely fresh result, preserving
every older input value and every original hidden/history/reference block.
No caller supplies a continuation execution theorem or separation certificate.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetSampler.Native

open Execution ClassicalWorkspace

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {environment : model.Environment} {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Releasing the four actual work cells returns exactly one caller write for every sample. -/
lemma into_hasSampleRecord (order : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    ∃ step : Store ctx → CShape.Value (.bits width) →
      Store ctx × (into (model := model) order output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (into (model := model) order output).execute environment Reference state =
          (kernelChoice state (fun _ => BitWord.Random.uniformBits width)).mapClassical
            (fun entry =>
              let result := step entry.1.1 entry.2
              (result.1, (entry.1.2.1, (entry.1.2.2, result.2))))) ∧
      ∀ (before : Store ctx) (sample : CShape.Value (.bits width)),
        (step before sample).1 = before.write output
          (arithmeticValue width (before.read order) (decodedWord sample)) := by
  unfold into
  apply withCells_sampleRecord_post (BitWord.Random.uniformBits width) environment ctx
    (shapes width)
    (fun cells _ transport _ =>
      body (model := model) (transport.liftInput order) cells (transport.liftWrite output))
    (fun sample before after => after = before.write output
      (arithmeticValue width (before.read order) (decodedWord sample)))
  intro inner cells distinct transport separated
  refine ⟨bodyStep (model := model) (transport.liftInput order) cells
    (transport.liftWrite output), ?_, ?_⟩
  · intro reference history _ initial
    exact body_execute (model := model) (transport.liftInput order) cells
      (transport.liftWrite output) reference initial
  · intro source before sample reads
    refine ⟨transport.restrict (bodyStep (model := model) (transport.liftInput order) cells
      (transport.liftWrite output) before sample).1, ?_,
      transport.workspaceTransport_restrict_readsAs _⟩
    rw [bodyStep_restrict_store (model := model) order cells distinct transport separated]
    rw [(transport.workspaceTransport_readsAs_restrict_iff).mp reads]

/-- Full stochastic execution and the exact fresh-output store are derived from
the actual caller. -/
lemma retained_hasSampleRecord (order : CInputRef ctx (.unsignedWord (width + 1)))
    (key : StorageKey) (fresh : key ∉ ctx.keys) :
    ∃ step : Store ctx → CShape.Value (.bits width) →
      Store (ResultCtx ctx width key fresh) × (retained (model := model) order key fresh).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (retained (model := model) order key fresh).execute environment Reference state =
          (kernelChoice state (fun _ => BitWord.Random.uniformBits width)).mapClassical
            (fun entry =>
              let result := step entry.1.1 entry.2
              (result.1, (entry.1.2.1, (entry.1.2.2, result.2))))) ∧
      ∀ (before : Store ctx) (sample : CShape.Value (.bits width)),
        (step before sample).1 =
          (before.pushRetained key (.unsignedWord width) fresh).write
            (CWriteRef.retainedHead ctx key (.unsignedWord width) fresh)
            (arithmeticValue width (before.read order) (decodedWord sample)) := by
  obtain ⟨innerStep, equation, correct⟩ := into_hasSampleRecord (model := model)
    (environment := environment) (order.underRetained key (.unsignedWord width) fresh)
    (CWriteRef.retainedHead ctx key (.unsignedWord width) fresh)
  let step := fun (before : Store ctx) (sample : CShape.Value (.bits width)) =>
    let result := innerStep (before.pushRetained key (.unsignedWord width) fresh) sample
    (result.1, ((), result.2))
  refine ⟨step, ?_, ?_⟩
  · intro reference history _ initial
    change (Circuit.seq (.retain ctx key (.unsignedWord width) fresh)
      (into (model := model) (order.underRetained key (.unsignedWord width) fresh)
        (CWriteRef.retainedHead ctx key (.unsignedWord width) fresh))).execute
          environment reference initial = _
    rw [Circuit.execute_seq, equation, Circuit.execute_retain]
    dsimp only [State.mapHistory, State.retain]
    erw [kernelChoice_mapClassical (R := Register.prod ctx.register reference)
      (afterMap := Classical.decEq _)]
    erw [ExecutionState.executionState_mapClassical_comp_instances
        (R := Register.prod ctx.register reference) (result := inferInstance),
      ExecutionState.executionState_mapClassical_comp_instances
        (R := Register.prod ctx.register reference) (result := inferInstance)]
    exact ExecutionState.executionState_mapClassical_congr
      (D := Store (ResultCtx ctx width key fresh) × (model.HiddenState ×
        (history × (retained (model := model) order key fresh).Path)))
      (kernelChoice initial (fun _ => BitWord.Random.uniformBits width)) rfl
  · intro before sample
    change (innerStep (before.pushRetained key (.unsignedWord width) fresh) sample).1 = _
    rw [correct, Store.read_pushRetained_underRetained]

/-- The complete actual record includes a frame for every original structural input. -/
lemma retained_hasSampleRecord_frame (order : CInputRef ctx (.unsignedWord (width + 1)))
    (key : StorageKey) (fresh : key ∉ ctx.keys) :
    ∃ step : Store ctx → CShape.Value (.bits width) →
      Store (ResultCtx ctx width key fresh) × (retained (model := model) order key fresh).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (retained (model := model) order key fresh).execute environment Reference state =
          (kernelChoice state (fun _ => BitWord.Random.uniformBits width)).mapClassical
            (fun entry =>
              let result := step entry.1.1 entry.2
              (result.1, (entry.1.2.1, (entry.1.2.2, result.2))))) ∧
      (∀ (before : Store ctx) (sample : CShape.Value (.bits width)),
        (step before sample).1 =
          (before.pushRetained key (.unsignedWord width) fresh).write
            (CWriteRef.retainedHead ctx key (.unsignedWord width) fresh)
            (arithmeticValue width (before.read order) (decodedWord sample))) ∧
      ∀ (before : Store ctx) (sample : CShape.Value (.bits width)) {shape : CShape}
        (input : CInputRef ctx shape),
        (step before sample).1.read (input.underRetained key (.unsignedWord width) fresh) =
          before.read input := by
  obtain ⟨step, equation, correct⟩ := retained_hasSampleRecord (model := model)
    (environment := environment) order key fresh
  refine ⟨step, equation, correct, ?_⟩
  intro before sample shape input
  rw [correct]
  exact (Store.read_write_of_not_mem_storageKeys
    (before.pushRetained key (.unsignedWord width) fresh)
    (CWriteRef.retainedHead ctx key (.unsignedWord width) fresh)
    (arithmeticValue width (before.read order) (decodedWord sample))
    (input.underRetained key (.unsignedWord width) fresh)
    (CInputRef.fresh_not_mem_storageKeys_underRetained input key (.unsignedWord width)
      fresh)).trans (Store.read_pushRetained_underRetained before key
        (.unsignedWord width) fresh input)

/-- Every actual valid-order sample has the specified nonzero in-range offset
and original inputs. -/
lemma retained_valid_samples (order : CInputRef ctx (.unsignedWord (width + 1)))
    (key : StorageKey) (fresh : key ∉ ctx.keys) :
    ∃ step : Store ctx → CShape.Value (.bits width) →
      Store (ResultCtx ctx width key fresh) × (retained (model := model) order key fresh).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (retained (model := model) order key fresh).execute environment Reference state =
          (kernelChoice state (fun _ => BitWord.Random.uniformBits width)).mapClassical
            (fun entry =>
              let result := step entry.1.1 entry.2
              (result.1, (entry.1.2.1, (entry.1.2.2, result.2))))) ∧
      (∀ (before : Store ctx) (sample : CShape.Value (.bits width)) {shape : CShape}
        (input : CInputRef ctx shape),
        (step before sample).1.read (input.underRetained key (.unsignedWord width) fresh) =
          before.read input) ∧
      ∀ (before : Store ctx) (sample : CShape.Value (.bits width)),
        2 ≤ (before.read order).toNat → (before.read order).toNat ≤ 2 ^ width →
        let actual := ((step before sample).1.read (resultRef ctx width key fresh)).toNat
        actual = offsetNat (before.read order).toNat (BitWord.Random.sampleEquiv width sample).val ∧
          1 ≤ actual ∧ actual < (before.read order).toNat ∧ actual < 2 ^ width := by
  obtain ⟨step, equation, correct, frame⟩ := retained_hasSampleRecord_frame (model := model)
    (environment := environment) order key fresh
  refine ⟨step, equation, frame, ?_⟩
  intro before sample atLeastTwo fits
  have value : ((step before sample).1.read (resultRef ctx width key fresh)).toNat =
      offsetNat (before.read order).toNat (BitWord.Random.sampleEquiv width sample).val := by
    rw [correct]
    change (((before.pushRetained key (.unsignedWord width) fresh).write
      (CWriteRef.retainedHead ctx key (.unsignedWord width) fresh)
      (arithmeticValue width (before.read order) (decodedWord sample))).read
        (.storage
          (CWriteRef.retainedHead ctx key (.unsignedWord width) fresh).toCStorageRef)).toNat = _
    rw [Store.read_write_same]
    exact arithmeticValue_toNat width (before.read order) (decodedWord sample) atLeastTwo fits
  dsimp only
  refine ⟨value, ?_⟩
  rw [value]
  exact offsetNat_bounds width (before.read order).toNat
    (BitWord.Random.sampleEquiv width sample).val atLeastTwo fits

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetSampler.Native
