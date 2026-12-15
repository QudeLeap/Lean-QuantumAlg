/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Transition
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Admission
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation.Anchor
import all QuantumAlg.Util.PMF

/-!
# One actual attempt contracts the probability that the persistent selector is empty

An incoming first success survives every subsequent attempt. When the
incoming option is empty, the actual fresh sample and measured phase
enter the same paid verifier. Every counted good pair fills the selector.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound

open Execution ClassicalRoutines
open ClassicalRoutines.FirstAccepted.Direct

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

private lemma bind_product_event {Input Tag Fresh : Type}
    (incoming : PMF Input) (fresh : PMF Fresh) (tag : Input → Tag)
    (olderEvent : Tag → Prop) (freshEvent : Fresh → Prop) :
    (incoming.bind (fun entry => fresh.map fun item => (tag entry, item))).toOuterMeasure
      {pair | olderEvent pair.1 ∧ freshEvent pair.2} =
    incoming.toOuterMeasure {entry | olderEvent (tag entry)} *
      fresh.toOuterMeasure {item | freshEvent item} := by
  rw [PMF.toOuterMeasure_bind_apply]
  have branch (entry : Input) :
      (fresh.map fun item => (tag entry, item)).toOuterMeasure
        {pair | olderEvent pair.1 ∧ freshEvent pair.2} =
      if olderEvent (tag entry) then fresh.toOuterMeasure {item | freshEvent item} else 0 := by
    rw [PMF.toOuterMeasure_map_apply]
    by_cases selected : olderEvent (tag entry) <;> simp [selected]
  simp_rw [branch, mul_ite, mul_zero]
  rw [PMF.toOuterMeasure_apply incoming, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro entry
  by_cases selected : olderEvent (tag entry) <;> simp [Set.indicator, selected]

private lemma empty_retain {width : Nat}
    (previous current : (CShape.option (.unsignedWord width)).Value)
    (empty : Optional.retainValue previous current = .optionNone) :
    previous = .optionNone ∧ current = .optionNone := by
  cases previous with
  | optionNone => exact ⟨rfl, empty⟩
  | optionSome prior => cases empty

private lemma measured_failure_bound {width : Nat} {ctx : RuntimeCtx .quantum}
    {Records SourceOutcome : Type} (distribution : PMF Records)
    (refs : FeedbackRefs ctx width) (selector : Optional.Separation (liftFeedback refs).selector)
    (measure : Records → Store (Readout ctx width))
    (recoverStore : Store (Readout ctx width) → Store (Readout ctx width))
    (decode : Store (Readout ctx width) → SourceOutcome) (good : SourceOutcome → Prop)
    (framed : ∀ input, (recoverStore input).read (selectorInput (liftFeedback refs)) =
      input.read (selectorInput (liftFeedback refs)))
    (returns : ∀ entry ∈ distribution.support, good (decode (measure entry)) →
      (recoverStore (measure entry)).read (FirstAccepted.cellRead (liftFeedback refs).result) ≠
        .optionNone) :
    distribution.toOuterMeasure
      {entry | Optional.selectedValue (liftFeedback refs).selector.selection
        (feedbackRecord refs (recoverStore (measure entry))).1 = .optionNone} ≤
    let joint := distribution.map (fun entry =>
      ((measure entry).read (selectorInput (liftFeedback refs)), decode (measure entry)))
    joint.toOuterMeasure {pair | CShape.packOption pair.1 = .optionNone ∧ ¬ good pair.2} := by
  dsimp only
  rw [PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_mono
  rintro entry ⟨none, supporting⟩
  have recorded := Optional.into_correct (model := CapacityQuery.model width)
    (FirstAccepted.cellRead (liftFeedback refs).result) (liftFeedback refs).selector selector
    (recoverStore (measure entry))
  have old : Optional.selectedValue (liftFeedback refs).selector.selection
      (recoverStore (measure entry)) =
      CShape.packOption ((measure entry).read (selectorInput (liftFeedback refs))) :=
    congrArg CShape.packOption (framed (measure entry))
  rw [old] at recorded
  have absent := empty_retain _ _ (recorded.symm.trans none)
  exact ⟨absent.1, fun counted => returns entry supporting counted absent.2⟩

private lemma attempt_failure_measured {N extra : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (odd : ¬ Even N) (bounds : RegisterBounds N (extra + modulusBits N))
    (ctx : RuntimeCtx .quantum) (wires : (CapacityQuery.layout (extra + modulusBits N)).wires =
      ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (extra + modulusBits N + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape (extra + modulusBits N)))
    (parameter : CWriteRef ctx (ParameterShape (extra + modulusBits N)))
    (refs : FeedbackRefs ctx (extra + modulusBits N))
    (sampleFree : sample.key ∉ modulus.storageKeys)
    (parameterFree : parameter.key ∉ modulus.storageKeys)
    (distinct : parameter.key ∉ (FirstAccepted.cellRead sample).storageKeys)
    (resultSelector : (liftFeedback refs).result.key ∉
      (selectorInput (liftFeedback refs)).storageKeys)
    (selection : Optional.Separation (liftFeedback refs).selector)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model (extra + modulusBits N)).HiddenState ×
      History))
    (legal : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (normalized : state.IsNormalized) :
    let width := extra + modulusBits N
    let actual := attempt modulus sample parameter refs wires
    let environment := CapacityQuery.environment bounds
    ((actual.execute environment Reference state).toPMF
      ((actual.execute_mass environment Reference state).trans normalized)).toOuterMeasure
        {entry | Optional.selectedValue (liftFeedback refs).selector.selection entry.1 =
          .optionNone} ≤
    let measured := CapacityObservation.code ctx width wires modulus sample parameter
    let source := (measured.execute environment Reference state).toPMF
      ((measured.execute_mass environment Reference state).trans normalized)
    let recorded := source.map (fun entry =>
      (entry.1.read (selectorInput (liftFeedback refs)),
        CapacityObservation.sourceRead extra ctx (FirstAccepted.cellRead sample) entry.1))
    recorded.toOuterMeasure {entry | CShape.packOption entry.1 = .optionNone ∧
      ¬ CapacityQuery.goodOutcome declared entry.2} := by
  let width := extra + modulusBits N
  let input := Probability.Input.ofSemiprimeModel declared
  let environment := CapacityQuery.environment bounds
  let measuredCode := CapacityObservation.code ctx width wires modulus sample parameter
  let measured := measuredCode.execute environment Reference state
  let measuredNorm := (measuredCode.execute_mass environment Reference state).trans normalized
  let distribution := measured.toPMF measuredNorm
  let oldAfter := selectorInput (liftFeedback refs)
  let later := fun store => Optional.selectedValue (liftFeedback refs).selector.selection store
  let value := CapacityObservation.sourceRead extra ctx (FirstAccepted.cellRead sample)
  let pair := fun store => (store.read oldAfter, value store)
  let failure := fun outcome : CapacityQuery.SourceOutcomeAt N width =>
    ¬ CapacityQuery.goodOutcome declared outcome
  let empty := fun stored : (CShape.product .bit (.unsignedWord width)).Value =>
    CShape.packOption stored = .optionNone
  obtain ⟨record, law, forStore⟩ := recover_good_record declared odd bounds
    (CapacityObservation.liftInput ctx width modulus)
    (CapacityObservation.liftInput ctx width (FirstAccepted.cellRead parameter))
    (FirstAccepted.cellRead (CapacityObservation.phaseRef ctx width)) (liftFeedback refs).result
  have readLaw := attempt_readoutPMF modulus sample parameter refs wires environment record
    law state normalized later
  have coherent := CapacityObservation.code_output_coherent input bounds ctx wires modulus
    sample parameter sampleFree parameterFree distinct state legal seeded
  have contraction :
      distribution.toOuterMeasure {entry | later (feedbackRecord refs (record entry.1).1).1 =
        .optionNone} ≤
      (distribution.map (fun entry => pair entry.1)).toOuterMeasure
        {entry | empty entry.1 ∧ failure entry.2} := by
    refine measured_failure_bound distribution refs selection Prod.fst
      (fun store => (record store).1) value (CapacityQuery.goodOutcome declared)
      (fun store => (forStore store).2 oldAfter resultSelector) ?_
    intro entry supported good none
    have positive := (ExecutionState.mem_support_toPMF_iff measured measuredNorm entry).mp
      supported
    have admitted := measured_good_admission declared ctx modulus sample parameter entry.1
      (coherent entry positive) good
    obtain ⟨divisor, present, _⟩ := (forStore entry.1).1 admitted
    have impossible : CShape.Value.optionSome (CShape.wordOfNat width divisor) = .optionNone :=
      present.symm.trans none
    cases impossible
  have failureLaw := congrArg
    (fun distribution : PMF (CShape.option (.unsignedWord width)).Value =>
      distribution.toOuterMeasure {value | value = .optionNone}) readLaw
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply] at failureLaw
  exact failureLaw.trans_le contraction

/-- The actual selector's remaining empty mass contracts by the original public one-round floor. -/
lemma attempt_failure_le {N extra : Nat} (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (odd : ¬ Even N) (bounds : RegisterBounds N (extra + modulusBits N))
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
    (resultSelector : (liftFeedback refs).result.key ∉
      (selectorInput (liftFeedback refs)).storageKeys)
    (selection : Optional.Separation (liftFeedback refs).selector)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model (extra + modulusBits N)).HiddenState ×
      History))
    (legal : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (normalized : state.IsNormalized) :
    let width := extra + modulusBits N
    let actual := attempt modulus sample parameter refs wires
    let environment := CapacityQuery.environment bounds
    ((actual.execute environment Reference state).toPMF
      ((actual.execute_mass environment Reference state).trans normalized)).toOuterMeasure
        {entry | Optional.selectedValue (liftFeedback refs).selector.selection entry.1 =
          .optionNone} ≤
    (state.toPMF normalized).toOuterMeasure
      {entry | Optional.selectedValue refs.selector.selection entry.1 = .optionNone} *
      (1 - ENNReal.ofReal ((1 : Real) / (48 * (width : Real)))) := by
  let width := extra + modulusBits N
  let input := Probability.Input.ofSemiprimeModel declared
  let old := selectorInput refs
  let failure := fun outcome : CapacityQuery.SourceOutcomeAt N width =>
    ¬ CapacityQuery.goodOutcome declared outcome
  let empty := fun stored : (CShape.product .bit (.unsignedWord width)).Value =>
    CShape.packOption stored = .optionNone
  have prefixLaw := CapacityObservation.code_source_with_earlier_toPMF input bounds ctx wires
    modulus sample parameter sampleFree distinct old sampleSelector parameterSelector state legal
    seeded normalized
  dsimp only [old] at prefixLaw
  rw [liftInput_selectorInput] at prefixLaw
  have complement : (CapacityQuery.sourceDistribution input bounds).toOuterMeasure
      {item | failure item} ≤
      1 - ENNReal.ofReal ((1 : Real) / (48 * (width : Real))) := by
    rw [PMF.eventProbability_eq_one_sub_complement]
    simp only [failure, not_not]
    exact tsub_le_tsub_left (CapacityQuery.source_good_mass_ge bounds declared odd) 1
  refine (attempt_failure_measured declared odd bounds ctx wires modulus sample parameter refs
    sampleFree parameterFree distinct resultSelector selection state legal seeded normalized).trans
    ?_
  refine (congrArg (fun measure => measure.toOuterMeasure
    {entry | empty entry.1 ∧ failure entry.2}) prefixLaw).trans_le ?_
  exact (bind_product_event (state.toPMF normalized)
    (CapacityQuery.sourceDistribution input bounds) (fun entry => entry.1.read old)
    empty failure).trans_le (mul_le_mul_right complement _)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound
