/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Sampler.Native.Caller

/-!
# Exact distribution of the executed stored-order sampler

The actual random-bit source is bijectively indexed by all integers below its
public power-of-two capacity. Its paid arithmetic output has exactly the full
remainder distribution, shifted by one. The retained execution record below
identifies this law with the value read from the same actual returned Store and
preserves every original structural input. No source outcome is discarded.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetSampler.Native

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

private lemma uniformBits_map_index (width : Nat) :
    (BitWord.Random.uniformBits width).map (BitWord.Random.sampleEquiv width) =
      finiteUniformPMF (Fin (2 ^ width)) := by
  ext index
  rw [PMF.map_apply, tsum_fintype]
  simp only [← Equiv.symm_apply_eq (BitWord.Random.sampleEquiv width),
    Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    BitWord.Random.randomUniformBits_sample, finiteUniformPMF_apply, Fintype.card_fin]

/-- The complete actual source mapped by its arithmetic offset has the exact remainder law. -/
lemma uniformBits_map_offset (width order : Nat) (atLeastTwo : 2 ≤ order)
    (fits : order ≤ 2 ^ width) :
    (BitWord.Random.uniformBits width).map
      (fun sample => offsetNat order (BitWord.Random.sampleEquiv width sample).val) =
      (ModuloSamplerProbe.moduloPMF (2 ^ width) (order - 1)
        (by omega) (by omega)).map (fun index => 1 + index.val) := by
  have source := uniformBits_map_index width
  change _ = ((finiteUniformPMF (Fin (2 ^ width))).map
    (ModuloSamplerProbe.remainder (order - 1) (by omega))).map
      (fun index => 1 + index.val)
  rw [← source, PMF.map_comp, PMF.map_comp]
  rfl

variable {model : ExecutionModel} [BitWord.Selected model]
  {environment : model.Environment} {ctx : RuntimeCtx model.kind} {width : Nat}

/-- The exact same returned scalar record realizes the full offset PMF and original input frame. -/
lemma retained_distributionRecord (order : CInputRef ctx (.unsignedWord (width + 1)))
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
      ∀ (before : Store ctx) (atLeastTwo : 2 ≤ (before.read order).toNat)
        (fits : (before.read order).toNat ≤ 2 ^ width),
        (BitWord.Random.uniformBits width).map
            (fun sample => ((step before sample).1.read (resultRef ctx width key fresh)).toNat) =
          (ModuloSamplerProbe.moduloPMF (2 ^ width) ((before.read order).toNat - 1)
            (by omega) (by omega)).map (fun index => 1 + index.val) := by
  obtain ⟨step, equation, frame, correct⟩ := retained_valid_samples (model := model)
    (environment := environment) order key fresh
  refine ⟨step, equation, frame, ?_⟩
  intro before atLeastTwo fits
  have values : (fun sample =>
      ((step before sample).1.read (resultRef ctx width key fresh)).toNat) =
        (fun sample => offsetNat (before.read order).toNat
          (BitWord.Random.sampleEquiv width sample).val) := by
    funext sample
    exact (correct before sample atLeastTwo fits).1
  rw [values]
  exact uniformBits_map_offset width (before.read order).toNat atLeastTwo fits

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetSampler.Native
