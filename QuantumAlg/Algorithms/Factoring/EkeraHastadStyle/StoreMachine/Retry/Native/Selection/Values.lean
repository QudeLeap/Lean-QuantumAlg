/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.ClassicalOp
public import
QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Output.Layout
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Selection.Decode
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Selection.Decode
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Success.Specification
import all
QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Output.Layout
import all QuantumAlg.Util.PMF

/-!
# Optional encoding and support of the original recovered factors
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeRetrySelection

noncomputable section

open Execution

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma map_point_of_singleton_fiber {Source Target : Type}
    (distribution : PMF Source) (read : Source → Target) (source : Source) (target : Target)
    (fiber : ∀ value, target = read value ↔ value = source) :
    distribution.map read target = distribution source := by
  rw [PMF.map_apply]
  simp only [fiber, tsum_ite_eq]

/-- Typed optional encoding has exactly the original empty value as its empty-output preimage. -/
lemma batch_outputValue_none {N : Nat} (specification : Input N) :
    (sampledBatchOutputPMF specification).map (LatticeBatchRecoveryOutput.outputValue (N := N))
        CShape.Value.optionNone = sampledBatchOutputPMF specification none := by
  apply map_point_of_singleton_fiber (sampledBatchOutputPMF specification)
    (LatticeBatchRecoveryOutput.outputValue (N := N)) none CShape.Value.optionNone
  intro value
  cases value <;> simp [LatticeBatchRecoveryOutput.outputValue]

lemma batch_outputValue_none_atCount {N sampleCount : Nat} (specification : Input N) :
    (sampledBatchOutputPMFAtCount specification sampleCount).map
      (LatticeBatchRecoveryOutput.outputValue (N := N))
        CShape.Value.optionNone = sampledBatchOutputPMFAtCount specification sampleCount none := by
  apply map_point_of_singleton_fiber (sampledBatchOutputPMFAtCount specification sampleCount)
    (LatticeBatchRecoveryOutput.outputValue (N := N)) none CShape.Value.optionNone
  intro value
  cases value <;> simp [LatticeBatchRecoveryOutput.outputValue]

/-- Every supported typed batch word decodes to its original checked nontrivial factor. -/
lemma batch_outputValue_some_sound {N : Nat} (specification : Input N)
    (word : CShape.Word (modulusBits N))
    (supported : CShape.Value.optionSome word ∈
      ((sampledBatchOutputPMF specification).map LatticeBatchRecoveryOutput.outputValue).support) :
    word.toNat ∣ N ∧ 1 < word.toNat ∧ word.toNat < N := by
  rw [PMF.mem_support_map_iff] at supported
  rcases supported with ⟨value, member, encoded⟩
  cases value with
  | none => cases encoded
  | some factor =>
      have wordEq : CShape.wordOfNat (modulusBits N) factor = word :=
        CShape.Value.optionSome.inj encoded
      have sound := sampledBatchOutputPMF_some_sound specification member
      have capacity : factor < CShape.wordModulus (modulusBits N) :=
        sound.2.2.trans_le specification.samplerInput.register_fits
      have decoded : word.toNat = factor := by
        rw [← wordEq, CShape.wordOfNat_val, Nat.mod_eq_of_lt capacity]
      exact decoded.symm ▸ sound

lemma batch_outputValue_some_sound_atCount {N sampleCount : Nat} (specification : Input N)
    (word : CShape.Word (modulusBits N))
    (supported : CShape.Value.optionSome word ∈
      ((sampledBatchOutputPMFAtCount specification sampleCount).map
        LatticeBatchRecoveryOutput.outputValue).support) :
    word.toNat ∣ N ∧ 1 < word.toNat ∧ word.toNat < N := by
  rw [PMF.mem_support_map_iff] at supported
  rcases supported with ⟨value, member, encoded⟩
  cases value with
  | none => cases encoded
  | some factor =>
      have wordEq : CShape.wordOfNat (modulusBits N) factor = word :=
        CShape.Value.optionSome.inj encoded
      have sound := sampledBatchOutputPMFAtCount_some_sound specification member
      have capacity : factor < CShape.wordModulus (modulusBits N) :=
        sound.2.2.trans_le specification.samplerInput.register_fits
      have decoded : word.toNat = factor := by
        rw [← wordEq, CShape.wordOfNat_val, Nat.mod_eq_of_lt capacity]
      exact decoded.symm ▸ sound

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeRetrySelection
