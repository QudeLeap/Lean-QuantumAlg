/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Queries
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.PathResources

/-! # The same paid prefix uses exactly its selected paths and their native charges -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

private abbrev nativeTimeRound (order phase : Nat) : Nat :=
  10 * (order + 1) + 1 + 1 + fourierTimeLimit phase + (phase + phase) +
    2 * (2 * phase + order)

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {countWidth capacity : Nat} (reads : RetryReads ctx countWidth)
    (environment : model.Environment)

private structure SamplingPathAdmission (round : Fin capacity → Circuit model ctx ctx)
    (count : Nat)
    (Ready : ∀ {Reference : Register} {H : Type} [Fintype H],
      State ctx Reference (model.HiddenState × H) → Prop) : Prop where
  representable : capacity ≤ 2 ^ countWidth
  countFits : count ≤ capacity
  compare : ∀ slot : Fin capacity, ∀ (Ref : Register) {H : Type} [Fintype H]
    (state : State ctx Ref (model.HiddenState × H)), Ready state →
      Ready ((selectSlot (model := model) reads slot.val).execute environment Ref state)
  slot : ∀ index : Fin capacity, ∀ (Ref : Register) {H : Type} [Fintype H]
    (state : State ctx Ref (model.HiddenState × H)), fixedCount reads state count → Ready state →
      let next := (selectedSlot reads index.val (round index)).execute environment Ref state
      fixedCount reads next count ∧ Ready next

variable (round : Fin capacity → Circuit model ctx ctx) (count : Nat)
    (Ready : ∀ {Reference : Register} {H : Type} [Fintype H],
      State ctx Reference (model.HiddenState × H) → Prop)
    (closure : SamplingPathAdmission reads environment round count @Ready)
    (Reference : Register) {H : Type} [Fintype H]
    (state : State ctx Reference (model.HiddenState × H))
    (fixed : fixedCount reads state count) (ready : Ready state)

private abbrev SampledPath := (selectedSampling reads capacity Fin.val round).Path

private abbrev SampledEntry := Store ctx × (model.HiddenState × (H × SampledPath reads round))

include Ready closure fixed ready in
/-- Positive records of the actual run identify the paid count on their actual path. -/
lemma selectedSampling_exact_paid_count (row : SampledEntry (H := H) reads round)
    (live : 0 < (((selectedSampling reads capacity Fin.val round).execute environment
      Reference state).block row).mass) :
    selectedCount reads capacity Fin.val round row.2.2.2 = count :=
  selectedSampling_prefix_count reads capacity count round closure.representable closure.countFits
    environment @Ready closure.slot Reference state fixed ready row live

include closure fixed ready in
/-- An independently bounded native round contributes exactly its selected per-path part. -/
lemma selectedSampling_paid_event_bound (event : Resource.Event model)
    (outside : ∀ coord, .classicalOperation coord ≠ event) (perRound : Nat)
    (each : ∀ slot, SupportedCharge reads environment (countCharge event) perRound @Ready
      (round slot))
    (row : SampledEntry (H := H) reads round)
    (live : 0 < (((selectedSampling reads capacity Fin.val round).execute environment
      Reference state).block row).mass) :
    ResourcePool.count event ((selectedSampling reads capacity Fin.val round).resourcePool
      row.2.2.2) ≤ count * perRound := by
  have bounded := selectedSampling_supported_count_le reads environment perRound @Ready capacity
    Fin.val round count event
    (fun slot path => selectSlot_count_zero_of_not_classical reads slot.val event outside path)
    closure.compare closure.slot each
    (fun slot => slot.isLt.trans_le closure.representable) Reference state fixed ready row live
  have actual := selectedSampling_exact_paid_count reads environment round count @Ready closure
    Reference state fixed ready row live
  rw [actual] at bounded
  exact bounded

include closure fixed ready in
/-- The same paid prefix sums only the actual quantum durations of its selected rounds. -/
lemma selectedSampling_paid_time_bound (perRound : Nat)
    (each : ∀ slot, SupportedCharge reads environment timeCharge perRound @Ready (round slot))
    (row : SampledEntry (H := H) reads round)
    (live : 0 < (((selectedSampling reads capacity Fin.val round).execute environment
      Reference state).block row).mass) :
    (selectedSampling reads capacity Fin.val round).quantumTime row.2.2.2 ≤ count * perRound := by
  have bounded := selectedSampling_supported_time_le reads environment perRound @Ready capacity
    Fin.val round count (fun slot path => selectSlot_quantumTime reads slot.val path)
    closure.compare closure.slot each
    (fun slot => slot.isLt.trans_le closure.representable) Reference state fixed ready row live
  have actual := selectedSampling_exact_paid_count reads environment round count @Ready closure
    Reference state fixed ready row live
  rw [actual] at bounded
  exact bounded

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
