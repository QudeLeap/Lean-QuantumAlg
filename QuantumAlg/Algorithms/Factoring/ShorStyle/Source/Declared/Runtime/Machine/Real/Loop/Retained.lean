/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Placement
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Domain

/-!
# The actual retained draw and parameter destinations

The two allocations shown here are exactly the opening instructions of each
real attempt. They preserve its original modulus, selector and zero bank.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop

open Execution ClassicalRoutines
open ClassicalRoutines.FirstAccepted.Direct
open CapacityRound

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private def retainedState {ctx : RuntimeCtx .quantum} {width : Nat}
    (env : (CapacityQuery.model width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History)) :
    State (parameterized ctx width) Reference
      ((CapacityQuery.model width).HiddenState × ((History × Unit) × Unit)) :=
  (parameterAllocation ctx width).execute env Reference
    ((sampleAllocation ctx width).execute env Reference state)

private lemma retained_normalized {ctx : RuntimeCtx .quantum} {width : Nat}
    (env : (CapacityQuery.model width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (normalized : state.IsNormalized) : (retainedState (width := width) env state).IsNormalized :=
  let first := sampleAllocation ctx width
  let after := first.execute env Reference state
  ((parameterAllocation ctx width).execute_mass env Reference after).trans
    ((first.execute_mass env Reference state).trans normalized)

private lemma retain_read_law {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (environment : model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) (normalized : state.IsNormalized)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    {observedShape : CShape} (observed : CInputRef ctx observedShape) :
    let actual := Circuit.retain (model := model) ctx key shape fresh
    (((actual.execute environment Reference state).toPMF
      ((actual.execute_mass environment Reference state).trans normalized)).map
      (fun item => item.1.read (observed.underRetained key shape fresh))) =
      (state.toPMF normalized).map (fun item => item.1.read observed) := by
  let actual := Circuit.retain (model := model) ctx key shape fresh
  let after := actual.execute environment Reference state
  have law := Circuit.execute_retain (environment := environment) state key shape fresh
  refine (mapped_readout state after _ law normalized
    ((actual.execute_mass environment Reference state).trans normalized) _).trans ?_
  apply congrArg (fun read => (state.toPMF normalized).map read)
  funext item
  exact Store.read_pushRetained_underRetained item.1 key shape fresh observed

private lemma retain_support {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (environment : model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (property : Store (ctx.addRetained key shape fresh) → Prop)
    (all : ∀ item, 0 < (state.block item).mass →
      property (item.1.pushRetained key shape fresh))
    (item : Store (ctx.addRetained key shape fresh) ×
      (model.HiddenState × (History × Unit)))
    (positive : 0 < (((Circuit.retain (model := model) ctx key shape fresh).execute
      environment Reference state).block item).mass) : property item.1 := by
  rw [Circuit.execute_retain] at positive
  obtain ⟨original, same, supporting⟩ := (ExecutionState.mapClassical_block_mass_pos_iff state
    (fun entry => (entry.1.pushRetained key shape fresh, (entry.2.1, (entry.2.2, ()))))
    item).mp positive
  rw [← congrArg Prod.fst same]
  exact all original supporting

/-- The actual two allocations preserve the supported entry data and empty-selector mass. -/
lemma retained_entry {N width : Nat} (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (ctx : RuntimeCtx .quantum) (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : FeedbackRefs ctx width) (env : (CapacityQuery.model width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (normalized : state.IsNormalized) (admitted : Admitted declared modulus refs state) :
    let before := retainedState (width := width) env state
    let beforeNorm := retained_normalized (width := width) env state normalized
    Admitted declared (liftSampleRead modulus width) (feedbackAtSample refs) before ∧
      emptyMass (feedbackAtSample refs) before beforeNorm = emptyMass refs state normalized := by
  let first := sampleAllocation ctx width
  let middle := first.execute env Reference state
  let before := retainedState (width := width) env state
  let middleNorm := (first.execute_mass env Reference state).trans normalized
  let beforeNorm := retained_normalized (width := width) env state normalized
  let readAtSample := liftSampleRead modulus width
  let refsAtSample := feedbackAtSample refs
  let allocated := fun {shape : CShape} (input : CInputRef ctx shape) =>
    input.underRetained ctx.canonicalFreshKey (Sampler.Capacity.SampleShape width)
      ctx.canonicalFreshKey_fresh
  let middleProperty (store : Store (sampled ctx width)) :=
    (store.read (allocated modulus)).toNat = N ∧
    SoundOrEmpty declared (CShape.packOption (store.read (allocated (selectorInput refs))))
  have middleLegal : ∀ item, 0 < (middle.block item).mass → middleProperty item.1 := by
    intro item positive
    apply retain_support env state ctx.canonicalFreshKey (Sampler.Capacity.SampleShape width)
      ctx.canonicalFreshKey_fresh middleProperty ?_ item positive
    intro origin supporting
    simp only [middleProperty, allocated, Store.read_pushRetained_underRetained]
    exact ⟨admitted.modulus_read origin supporting, admitted.selector_sound origin supporting⟩
  let beforeProperty (store : Store (parameterized ctx width)) :=
    (store.read readAtSample).toNat = N ∧
    SoundOrEmpty declared (selectorValue refsAtSample store)
  have beforeLegal : ∀ item, 0 < (before.block item).mass → beforeProperty item.1 := by
    intro item positive
    apply retain_support env middle (sampled ctx width).canonicalFreshKey (ParameterShape width)
      (sampled ctx width).canonicalFreshKey_fresh beforeProperty ?_ item positive
    intro origin supporting
    change _ ∧ SoundOrEmpty declared (CShape.packOption
      ((origin.1.pushRetained _ _ _).read (selectorInput refsAtSample)))
    rw [← sampled_selector]
    simpa only [readAtSample, liftSampleRead, Store.read_pushRetained_underRetained] using
      middleLegal origin supporting
  have beforeSeed : BasisSeeded.Holds (parameterized ctx width).quantumLayout.zeroLabel before :=
    BasisSeeded.retain env _ middle
      (BasisSeeded.retain env _ state admitted.seeded ctx.canonicalFreshKey
        (Sampler.Capacity.SampleShape width) ctx.canonicalFreshKey_fresh)
      (sampled ctx width).canonicalFreshKey (ParameterShape width)
      (sampled ctx width).canonicalFreshKey_fresh
  have oldMass : emptyMass refsAtSample before beforeNorm = emptyMass refs state normalized := by
    have one := retain_read_law env state normalized ctx.canonicalFreshKey
      (Sampler.Capacity.SampleShape width) ctx.canonicalFreshKey_fresh (selectorInput refs)
    have two := retain_read_law env middle middleNorm (sampled ctx width).canonicalFreshKey
      (ParameterShape width) (sampled ctx width).canonicalFreshKey_fresh
      (allocated (selectorInput refs))
    let event : Set ((CShape.product .bit (.unsignedWord width)).Value) :=
      {value | CShape.packOption value = .optionNone}
    have both := congrArg (fun d => d.toOuterMeasure event) (two.trans one)
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply] at both
    exact both
  exact ⟨⟨fun item positive => (beforeLegal item positive).1,
    fun item positive => (beforeLegal item positive).2, beforeSeed⟩, oldMass⟩

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop
