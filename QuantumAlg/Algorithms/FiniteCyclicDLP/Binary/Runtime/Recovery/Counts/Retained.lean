/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Attempt
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Support

/-! # The actual checked candidate preserves a disjoint paid count -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalAlgorithms.Modular ClassicalRoutines OrderRecovery.Native

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

private lemma mapped_state_preserves_count {model : ExecutionModel}
    {ctx : RuntimeCtx model.kind} {countWidth : Nat} (reads : RetryReads ctx countWidth)
    {Reference : Register} {H K : Type} [Fintype H] [Fintype K]
    [decision : DecidableEq (Store ctx × (model.HiddenState × K))]
    (before : State ctx Reference (model.HiddenState × H))
    (after : State ctx Reference (model.HiddenState × K))
    (record : Store ctx × (model.HiddenState × H) → Store ctx × (model.HiddenState × K))
    (execution : after = @ExecutionState.mapClassical _ _ _ _ _ decision before record)
    (preserved : ∀ entry, ((record entry).1.read reads.count).toNat =
      (entry.1.read reads.count).toNat)
    (count : Nat) (fixed : fixedCount (model := model) reads before count) :
    fixedCount (model := model) reads after count := by
  intro returned live
  have retained := (congrArg (fun current : State ctx Reference (model.HiddenState × K) =>
    0 < (current.block returned).mass) execution).mp live
  obtain ⟨entry, identified, previous⟩ :=
    (@ExecutionState.mapClassical_block_mass_pos_iff _ _ _ _ decision _
      before record returned).mp retained
  exact (congrArg (fun row => (row.1.read reads.count).toNat) identified.symm).trans
    ((preserved entry).trans (fixed entry previous))

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)
    {ctx : RuntimeCtx .quantum} {countWidth : Nat}

local notation "geom" => Geometry.ofProblem source
local notation "m" => Geometry.model geom G
local notation "t" => OrderPreparation.width source

private lemma recoverSample_retainsCount (inputs : Inputs geom G ctx)
    (sample : CInputRef ctx (sampleShape geom)) (selection : FirstAccepted.Refs ctx t)
    (distinct : (selectorKeys selection).Nodup) (spec : ModulusSpec t)
    (modulus : spec.modulus = source.order) (quantum : (geom).oracleModel.Interpretation)
    (reads : RetryReads ctx countWidth)
    (apart : ∀ key ∈ selectorKeys selection, key ∉ reads.count.storageKeys)
    (Reference : Register) {H : Type} [Fintype H]
    (before : State ctx Reference ((m).HiddenState × H)) (value : Nat)
    (fixed : fixedCount (model := m) reads before value) :
    fixedCount (model := m) reads ((recoverSample inputs sample selection).execute
      (recoveryEnvironmentAt quantum) Reference before) value := by
  let code := recoverSample inputs sample selection
  let environment := recoveryEnvironmentAt (G := G) quantum
  obtain ⟨record, execution, law⟩ :=
    recoverSample_original source inputs sample selection distinct spec modulus quantum
  let mapped (row : Store ctx × ((m).HiddenState × H)) :
      Store ctx × ((m).HiddenState × (H × code.Path)) :=
    let result := record (row.1, row.2.1)
    (result.1.1, (result.1.2, (row.2.2, result.2)))
  let decision : DecidableEq (Store ctx × ((m).HiddenState × (H × code.Path))) := inferInstance
  have same : code.execute environment Reference before =
      @ExecutionState.mapClassical _ _ _ _ _ decision before mapped :=
    execution Reference before
  have keep (entry : Store ctx × ((m).HiddenState × H)) :
      ((mapped entry).1.read reads.count).toNat = (entry.1.read reads.count).toNat :=
    congrArg CShape.Value.toNat ((law (entry.1, entry.2.1)).1 reads.count apart)
  exact mapped_state_preserves_count (model := m) (decision := decision) reads before
    (code.execute environment Reference before) mapped same keep value fixed

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
