/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Transition
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Sound
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Admission
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation.Anchor
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation.Coherence

/-!
# The actual completed attempt supplies the next round's admitted state

The original modulus is preserved. Every new present payload is a checked
factor, while an existing first success remains the same earlier value.
The real even-modulus arm leaves a present factor after a single attempt.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound

open Execution ClassicalRoutines
open ClassicalRoutines.FirstAccepted.Direct

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma retain_sound {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (earlier current : (CShape.option (.unsignedWord width)).Value)
    (oldSound : SoundOrEmpty declared earlier) (newSound : SoundOrEmpty declared current) :
    SoundOrEmpty declared (Optional.retainValue earlier current) := by
  cases earlier with
  | optionNone => exact newSound
  | optionSome word => exact oldSound

private lemma retain_present {width : Nat}
    (earlier : (CShape.option (.unsignedWord width)).Value) (word : CShape.Word width) :
    Optional.retainValue earlier (.optionSome word) ≠ .optionNone := by
  cases earlier <;> simp [Optional.retainValue]

private def AdmittedRead {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (values : CShape.Word (width + 1) × (CShape.option (.unsignedWord width)).Value) : Prop :=
  values.1.toNat = N ∧ SoundOrEmpty declared values.2 ∧
    (Even N → values.2 ≠ .optionNone)

private lemma supported_tag {Initial Measured Tag Draw : Type}
    (initial : PMF Initial) (measured : PMF Measured) (draw : PMF Draw)
    (tag : Initial → Tag) (observe : Measured → Tag × Draw)
    (law : measured.map observe = initial.bind (fun item => draw.map fun d => (tag item, d)))
    (record : Measured) (positive : record ∈ measured.support) :
    ∃ original ∈ initial.support, tag original = (observe record).1 := by
  have observed : observe record ∈ (measured.map observe).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨record, positive, rfl⟩
  rw [law] at observed
  obtain ⟨original, supported, paired⟩ := (PMF.mem_support_bind_iff _ _ _).1 observed
  obtain ⟨drawn, _, requested⟩ := (PMF.mem_support_map_iff _ _ _).1 paired
  exact ⟨original, supported, congrArg Prod.fst requested⟩

private lemma feedback_preserves_domain {N width : Nat} {ctx : RuntimeCtx .quantum}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (modulus : CInputRef (Readout ctx width) (.unsignedWord (width + 1)))
    (refs : FeedbackRefs ctx width)
    (frame : FeedbackFrame modulus (liftFeedback refs))
    (store : Store (Readout ctx width))
    (represented : (store.read modulus).toNat = N)
    (prior : SoundOrEmpty declared
      (Optional.selectedValue (liftFeedback refs).selector.selection store))
    (returned : SoundOrEmpty declared
      (store.read (FirstAccepted.cellRead (liftFeedback refs).result)))
    (evenResult : Even N → store.read (FirstAccepted.cellRead (liftFeedback refs).result) =
      .optionSome (CShape.wordOfNat width 2)) :
    let next := (feedbackRecord refs store).1
    let nextValue := Optional.selectedValue (liftFeedback refs).selector.selection next
    (next.read modulus).toNat = N ∧ SoundOrEmpty declared nextValue ∧
      (Even N → nextValue ≠ .optionNone) := by
  let placed := liftFeedback refs
  let result := FirstAccepted.cellRead placed.result
  have update := Optional.into_correct (model := CapacityQuery.model width) result
    placed.selector frame.distinct store
  have kept := Optional.into_callerFrame (model := CapacityQuery.model width) result
    placed.selector store modulus frame.acceptedModulus frame.selectedModulus frame.unpackedModulus
  refine ⟨(congrArg CShape.Value.toNat kept).trans represented, ?_, ?_⟩
  · exact update.symm ▸ retain_sound declared _ _ prior returned
  · intro even
    unfold placed result at update
    rw [update, evenResult even]
    exact retain_present _ _

private lemma observed_prior_sound {N extra : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : RegisterBounds N (extra + modulusBits N))
    (ctx : RuntimeCtx .quantum) (wires : (CapacityQuery.layout (extra + modulusBits N)).wires =
      ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (extra + modulusBits N + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape (extra + modulusBits N)))
    (parameter : CWriteRef ctx (ParameterShape (extra + modulusBits N)))
    (refs : FeedbackRefs ctx (extra + modulusBits N))
    (sampleFree : sample.key ∉ modulus.storageKeys)
    (distinct : parameter.key ∉ (FirstAccepted.cellRead sample).storageKeys)
    (sampleSelector : sample.key ∉ (selectorInput refs).storageKeys)
    (parameterSelector : parameter.key ∉ (selectorInput refs).storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model (extra + modulusBits N)).HiddenState ×
      History))
    (legal : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (valid : ∀ entry, 0 < (state.block entry).mass →
      SoundOrEmpty declared (Optional.selectedValue refs.selector.selection entry.1))
    (normalized : state.IsNormalized) :
    let width := extra + modulusBits N
    let code := CapacityObservation.code ctx width wires modulus sample parameter
    let env := CapacityQuery.environment bounds
    let observed := code.execute env Reference state
    let observedNorm := (code.execute_mass env Reference state).trans normalized
    ∀ entry ∈ (observed.toPMF observedNorm).support,
      SoundOrEmpty declared
        (CShape.packOption (entry.1.read (selectorInput (liftFeedback refs)))) := by
  let width := extra + modulusBits N
  let input := Probability.Input.ofSemiprimeModel declared
  let environment := CapacityQuery.environment bounds
  let observedCode := CapacityObservation.code ctx width wires modulus sample parameter
  let observed := observedCode.execute environment Reference state
  let observedNorm := (observedCode.execute_mass environment Reference state).trans normalized
  let old := selectorInput refs
  let older := selectorInput (liftFeedback refs)
  have prefixLaw := CapacityObservation.code_source_with_earlier_toPMF input bounds ctx wires
    modulus sample parameter sampleFree distinct old sampleSelector parameterSelector state legal
    seeded normalized
  dsimp only [old] at prefixLaw
  rw [liftInput_selectorInput] at prefixLaw
  dsimp only
  intro measured measuredSupport
  obtain ⟨earlier, earlierSupport, sameOld⟩ :=
    supported_tag (state.toPMF normalized) (observed.toPMF observedNorm)
      (CapacityQuery.sourceDistribution input bounds) (fun item => item.1.read old)
      (fun item => (item.1.read older,
        CapacityObservation.sourceRead extra ctx (FirstAccepted.cellRead sample) item.1))
      prefixLaw measured measuredSupport
  change earlier.1.read old = measured.1.read older at sameOld
  rw [← sameOld]
  exact valid earlier ((ExecutionState.mem_support_toPMF_iff state normalized earlier).1
    earlierSupport)

/-- Supported outputs of the actual completed attempt preserve the loop's admission domain. -/
lemma attempt_preservation {N extra : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : RegisterBounds N (extra + modulusBits N))
    (ctx : RuntimeCtx .quantum) (wires : (CapacityQuery.layout (extra + modulusBits N)).wires =
      ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (extra + modulusBits N + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape (extra + modulusBits N)))
    (parameter : CWriteRef ctx (ParameterShape (extra + modulusBits N)))
    (refs : FeedbackRefs ctx (extra + modulusBits N))
    (sampleFree : sample.key ∉ modulus.storageKeys)
    (parameterFree : parameter.key ∉ modulus.storageKeys)
    (distinct : parameter.key ∉ (FirstAccepted.cellRead sample).storageKeys)
    (sampleSelector : sample.key ∉ (selectorInput refs).storageKeys)
    (parameterSelector : parameter.key ∉ (selectorInput refs).storageKeys)
    (frame : FeedbackFrame modulus refs)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model (extra + modulusBits N)).HiddenState ×
      History))
    (legal : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (valid : ∀ entry, 0 < (state.block entry).mass →
      SoundOrEmpty declared (Optional.selectedValue refs.selector.selection entry.1))
    (normalized : state.IsNormalized) :
    let width := extra + modulusBits N
    let actual := (attempt modulus sample parameter refs wires).execute
      (CapacityQuery.environment bounds) Reference state
    ∀ entry, 0 < (actual.block entry).mass →
      (entry.1.read (CapacityObservation.liftInput ctx width modulus)).toNat = N ∧
      SoundOrEmpty declared (Optional.selectedValue (liftFeedback refs).selector.selection
        entry.1) ∧
      (Even N → Optional.selectedValue (liftFeedback refs).selector.selection entry.1 ≠
        .optionNone) := by
  let width := extra + modulusBits N
  let input := Probability.Input.ofSemiprimeModel declared
  let environment := CapacityQuery.environment bounds
  let observedCode := CapacityObservation.code ctx width wires modulus sample parameter
  let observed := observedCode.execute environment Reference state
  let observedNorm := (observedCode.execute_mass environment Reference state).trans normalized
  let actualCode := attempt modulus sample parameter refs wires
  let actual := actualCode.execute environment Reference state
  let actualNorm := (actualCode.execute_mass environment Reference state).trans normalized
  let older := selectorInput (liftFeedback refs)
  let modulusAfter := CapacityObservation.liftInput ctx width modulus
  let chosen := fun store => Optional.selectedValue (liftFeedback refs).selector.selection store
  let read := fun store : Store (CapacityObservation.post ctx width) =>
    (store.read modulusAfter, chosen store)
  let pastFrame := liftFeedback_frame modulus refs frame
  obtain ⟨record, law, source⟩ := recover_sound_record declared bounds modulusAfter
    (CapacityObservation.liftInput ctx width (FirstAccepted.cellRead parameter))
    (FirstAccepted.cellRead (CapacityObservation.phaseRef ctx width)) (liftFeedback refs).result
  have readLaw := attempt_readoutPMF modulus sample parameter refs wires environment
    record law state normalized read
  have coherence := CapacityObservation.code_output_coherent input bounds ctx wires modulus
    sample parameter sampleFree parameterFree distinct state legal seeded
  dsimp only
  intro entry positive
  have appears : read entry.1 ∈ ((actual.toPMF actualNorm).map (fun item => read item.1)).support :=
    (PMF.mem_support_map_iff _ _ _).2
      ⟨entry, (ExecutionState.mem_support_toPMF_iff actual actualNorm entry).2 positive, rfl⟩
  rw [readLaw] at appears
  obtain ⟨measured, measuredSupport, sameRead⟩ := (PMF.mem_support_map_iff _ _ _).1 appears
  have prior := observed_prior_sound declared bounds ctx wires modulus sample parameter refs
    sampleFree distinct sampleSelector parameterSelector state legal seeded valid normalized
    measured measuredSupport
  have measuredPositive :=
    (ExecutionState.mem_support_toPMF_iff observed observedNorm measured).1 measuredSupport
  have measuredCoherent := coherence measured measuredPositive
  rw [CapacityObservation.dataInput, lift_pair, lift_pair] at measuredCoherent
  have represented : (measured.1.read modulusAfter).toNat = N := measuredCoherent.1
  let recovered := (record measured.1).1
  have recoveredModulus : (recovered.read modulusAfter).toNat = N :=
    (congrArg CShape.Value.toNat ((source measured.1).2 modulusAfter pastFrame.resultModulus)).trans
      represented
  have recoveredPrior : SoundOrEmpty declared (chosen recovered) := by
    change SoundOrEmpty declared (CShape.packOption (recovered.read older))
    rw [(source measured.1).2 older pastFrame.resultSelector]
    exact prior
  have legalFactor := (source measured.1).1 represented
  have next : AdmittedRead declared (read (feedbackRecord refs recovered).1) :=
    feedback_preserves_domain declared modulusAfter refs pastFrame recovered
      recoveredModulus recoveredPrior legalFactor.1 legalFactor.2
  have recorded : AdmittedRead declared (read entry.1) := sameRead ▸ next
  exact recorded

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound
