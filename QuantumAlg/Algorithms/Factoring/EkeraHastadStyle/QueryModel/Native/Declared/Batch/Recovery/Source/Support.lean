/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Distribution
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Output.Layout

/-!
# Source support and encoded empty output for one EH batch

This proof uses the independently sampled finite output distribution and
its existing optional-word encoding.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch.Recovery

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma map_point_of_singleton_fiber {Source Target : Type}
    (distribution : PMF Source) (read : Source → Target) (source : Source) (target : Target)
    (fiber : ∀ value, target = read value ↔ value = source) :
    distribution.map read target = distribution source := by
  rw [PMF.map_apply]
  calc
    (∑' value, if target = read value then distribution value else 0) =
        ∑' value, if value = source then distribution value else 0 := by
      apply tsum_congr
      intro value
      by_cases equal : target = read value
      · have same := (fiber value).mp equal
        simp [equal, same]
      · have different : value ≠ source := fun same => equal ((fiber value).mpr same)
        simp [equal, different]
    _ = distribution source := tsum_ite_eq source distribution

/-- Encoding the independent recovered source as an optional word preserves
the exact empty-result probability. -/
lemma packed_none {N : Nat} (input : Input N) :
    ((sampledBatchOutputPMF input).map
      (LatticeBatchRecoveryOutput.outputValue (N := N))) .optionNone =
        sampledBatchOutputPMF input none := by
  apply map_point_of_singleton_fiber (sampledBatchOutputPMF input)
    (LatticeBatchRecoveryOutput.outputValue (N := N)) none .optionNone
  intro value
  cases value <;> simp [LatticeBatchRecoveryOutput.outputValue]

variable (N : Nat) (input : Input N)

/-- A populated value supported by the independently sampled and encoded
one-batch source law is a checked nontrivial factor. -/
lemma sourceOutput_some_sound (word : CShape.Word (modulusBits N))
    (supported : CShape.Value.optionSome word ∈
      (((sampledBatchOutputPMF input).map
        LatticeBatchRecoveryOutput.outputValue).support)) :
    word.toNat ∣ N ∧ 1 < word.toNat ∧ word.toNat < N := by
  rw [PMF.mem_support_map_iff] at supported
  rcases supported with ⟨value, member, encoded⟩
  cases value with
  | none => cases encoded
  | some factor =>
      have wordEq : CShape.wordOfNat (modulusBits N) factor = word :=
        CShape.Value.optionSome.inj encoded
      have sound := sampledBatchOutputPMF_some_sound input member
      have capacity : factor < CShape.wordModulus (modulusBits N) :=
        sound.2.2.trans_le input.samplerInput.register_fits
      have decoded : word.toNat = factor := by
        rw [← wordEq, CShape.wordOfNat_val, Nat.mod_eq_of_lt capacity]
      exact decoded.symm ▸ sound


end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch.Recovery
