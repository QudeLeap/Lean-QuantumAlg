/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Transition
import all QuantumAlg.Core.Execution.State.Support

/-!
# Supported input and persistent failure of the chronological loop

The actual caller modulus, the sound persistent selector and the physical
zero bank are sufficient for the next round.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop

open Execution ClassicalRoutines
open ClassicalRoutines.FirstAccepted.Direct
open CapacityRound

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private abbrev selectorValue {ctx : RuntimeCtx .quantum} {width : Nat}
    (refs : FeedbackRefs ctx width) (store : Store ctx) :=
  Optional.selectedValue refs.selector.selection store

/-- Every supported block enters a real round with the same modulus and valid earlier selector. -/
structure Admitted {ctx : RuntimeCtx .quantum} {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference History) : Prop where
  modulus_read : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N
  selector_sound : ∀ entry, 0 < (state.block entry).mass →
    SoundOrEmpty declared (selectorValue refs entry.1)
  seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state

private lemma admitted_mapHistory {ctx : RuntimeCtx .quantum} {N width : Nat}
    {declared : NumberTheory.Factoring.SemiprimeFactorModel N}
    {modulus : CInputRef ctx (.unsignedWord (width + 1))} {refs : FeedbackRefs ctx width}
    {Reference : Register} {H K : Type} [Fintype H] [Fintype K]
    (state : State ctx Reference H) (admitted : Admitted declared modulus refs state)
    (update : H → K) : Admitted declared modulus refs (state.mapHistory update) :=
  ⟨State.supported_store_mapHistory state update (fun store => (store.read modulus).toNat = N)
      admitted.modulus_read,
    State.supported_store_mapHistory state update
      (fun store => SoundOrEmpty declared (selectorValue refs store)) admitted.selector_sound,
    BasisSeeded.mapHistory _ state admitted.seeded update⟩

private def emptyMass {ctx : RuntimeCtx .quantum} {width : Nat} (refs : FeedbackRefs ctx width)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference History) (normalized : state.IsNormalized) : ENNReal :=
  (state.toPMF normalized).toOuterMeasure {entry | selectorValue refs entry.1 = .optionNone}

private lemma mapped_readout {C D Value : Type} [Fintype C] [Fintype D] {R : Register}
    {decision : DecidableEq D} (source : ExecutionState C R) (output : ExecutionState D R)
    (update : C → D) (law : output = @ExecutionState.mapClassical C D _ _ R decision source update)
    (sourceNorm : source.IsNormalized) (outputNorm : output.IsNormalized) (read : D → Value) :
    (output.toPMF outputNorm).map read = (source.toPMF sourceNorm).map (read ∘ update) := by
  let _ : DecidableEq D := decision
  subst output
  rw [ExecutionState.toPMF_mapClassical, PMF.map_comp]

private lemma emptyMass_mapHistory {ctx : RuntimeCtx .quantum} {width : Nat}
    (refs : FeedbackRefs ctx width) {Reference : Register} {H K : Type} [Fintype H] [Fintype K]
    (state : State ctx Reference H) (normalized : state.IsNormalized) (update : H → K) :
    emptyMass refs (state.mapHistory update) ((State.mapHistory_mass state update).trans normalized)
      = emptyMass refs state normalized := by
  unfold emptyMass State.mapHistory
  rw [ExecutionState.toPMF_mapClassical, PMF.toOuterMeasure_map_apply]
  rfl

private lemma emptyMass_zero_of_support {ctx : RuntimeCtx .quantum} {width : Nat}
    (refs : FeedbackRefs ctx width) {Reference : Register} {H : Type} [Fintype H]
    (state : State ctx Reference H) (normalized : state.IsNormalized)
    (present : ∀ item, 0 < (state.block item).mass →
      selectorValue refs item.1 ≠ .optionNone) : emptyMass refs state normalized = 0 := by
  apply le_antisymm ?_ bot_le
  calc
    _ ≤ (state.toPMF normalized).toOuterMeasure ∅ := by
      apply PMF.toOuterMeasure_mono
      rintro item ⟨empty, supported⟩
      have positive := (ExecutionState.mem_support_toPMF_iff state normalized item).mp supported
      exact False.elim (present item positive empty)
    _ = 0 := by simp

/-- Per-round failure ratio at the public capacity. -/
def failureRatio (width : Nat) : ENNReal :=
  1 - ENNReal.ofReal ((1 : Real) / (48 * (width : Real)))

/-- The actual round supplies the next admission and its conditional remaining empty mass. -/
structure StepResult {ctx : RuntimeCtx .quantum} {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference History) (normalized : state.IsNormalized)
    (incoming : ENNReal) : Prop where
  admitted : Admitted declared modulus refs state
  odd : ¬ Even N → emptyMass refs state normalized ≤ incoming * failureRatio width
  even : Even N → emptyMass refs state normalized = 0

private lemma stepResult_mapHistory {ctx : RuntimeCtx .quantum} {N width : Nat}
    {declared : NumberTheory.Factoring.SemiprimeFactorModel N}
    {modulus : CInputRef ctx (.unsignedWord (width + 1))} {refs : FeedbackRefs ctx width}
    {Reference : Register} {H K : Type} [Fintype H] [Fintype K]
    {state : State ctx Reference H} {normalized : state.IsNormalized} {incoming : ENNReal}
    (result : StepResult declared modulus refs state normalized incoming) (update : H → K) :
    StepResult declared modulus refs (state.mapHistory update)
      ((State.mapHistory_mass state update).trans normalized) incoming :=
  ⟨admitted_mapHistory state result.admitted update,
    fun odd => (emptyMass_mapHistory refs state normalized update).trans_le (result.odd odd),
    fun even => (emptyMass_mapHistory refs state normalized update).trans (result.even even)⟩

private lemma stepResult_transport {ctx : RuntimeCtx .quantum} {N width : Nat}
    {declared : NumberTheory.Factoring.SemiprimeFactorModel N}
    {modulus : CInputRef ctx (.unsignedWord (width + 1))} {refs : FeedbackRefs ctx width}
    {Reference : Register} {H : Type} [Fintype H]
    {before after : State ctx Reference H} {incoming expected : ENNReal}
    {beforeNorm : before.IsNormalized} {afterNorm : after.IsNormalized}
    (result : StepResult declared modulus refs before beforeNorm incoming)
    (sameState : before = after) (sameMass : incoming = expected) :
    StepResult declared modulus refs after afterNorm expected := by
  subst after expected
  exact result

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop
