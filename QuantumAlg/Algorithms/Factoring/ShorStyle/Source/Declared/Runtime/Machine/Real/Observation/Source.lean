/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation.Joint
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.SourceMass
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Readout.Labels
import all QuantumAlg.Core.Execution.Reference.Support
import all QuantumAlg.Util.PMF.FiniteWeights

/-!
# The actual retained source sample and phase point law

Discarding only the high padding bits recovers the original uniform sixteen
proposal words. The actual detector law is conditioned on the base computed
from those same proposals. All original Reference entries factor with the
same joint point probability.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma lower_average (extra active count : Nat)
    (weight : Fin (2 ^ (count * active)) → ℂ) :
    (∑ raw : Fin (2 ^ (count * (extra + active))),
      (((2 ^ (count * (extra + active)) : Nat) : ℝ)⁻¹ : ℂ) *
        weight (Sampler.Capacity.split extra active count raw).2) =
      ∑ chosen : Fin (2 ^ (count * active)),
        (((2 ^ (count * active) : Nat) : ℝ)⁻¹ : ℂ) * weight chosen := by
  have push := PMF.sum_map_toReal_mul (finiteUniformPMF (Fin (2 ^ (count * (extra + active)))))
    (fun raw => (Sampler.Capacity.split extra active count raw).2) weight
  rw [Sampler.Capacity.split_uniform] at push
  simpa only [finiteUniformPMF_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.ofReal_inv] using push.symm

private lemma lower_point_weight {A B : Type} [Fintype A] [DecidableEq A] [Finite B]
    (source : PMF A) (phase : A → PMF B) (outcome : A × B) :
    (∑ chosen : A, ((source chosen).toReal : ℂ) *
      ((if chosen = outcome.1 then 1 else 0) * ((phase chosen outcome.2).toReal : ℂ))) =
      ((source.bind (fun chosen => (phase chosen).map fun actual => (chosen, actual))
        outcome).toReal : ℂ) := by
  let := Fintype.ofFinite B
  let kernel := fun chosen => (phase chosen).map fun actual => (chosen, actual)
  let indicator := fun actual : A × B => if actual = outcome then (1 : ℂ) else 0
  refine Eq.trans ?_ ((PMF.sum_bind_toReal_mul source kernel indicator).symm.trans
    (PMF.sum_toReal_indicator (source.bind kernel) outcome))
  apply Finset.sum_congr rfl
  intro chosen _
  apply congrArg (fun conditional : ℂ => ((source chosen).toReal : ℂ) * conditional)
  dsimp only [kernel]
  rw [PMF.sum_map_toReal_mul]
  by_cases matching : chosen = outcome.1
  · subst chosen
    rcases outcome with ⟨chosen, selected⟩
    simp [indicator]
  · have absent (value : B) : (chosen, value) ≠ outcome :=
      fun same => matching (congrArg Prod.fst same)
    simp [indicator, matching, absent]

/-- The actual source law holds jointly with any older read disjoint from the two sampler writes. -/
lemma code_source_weighted_point {N extra : Nat} (input : Input N)
    (bounds : RegisterBounds N (extra + modulusBits N))
    (ctx : RuntimeCtx .quantum) (wires : (CapacityQuery.layout (extra + modulusBits N)).wires =
      ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (extra + modulusBits N + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape (extra + modulusBits N)))
    (parameter : CWriteRef ctx (ParameterShape (extra + modulusBits N)))
    (sampleFree : sample.key ∉ modulus.storageKeys)
    (parameterFree : parameter.key ∉ (FirstAccepted.cellRead sample).storageKeys)
    {shape : CShape} (earlier : CInputRef ctx shape) (weightEarlier : shape.Value → ℂ)
    (sampleEarlier : sample.key ∉ earlier.storageKeys)
    (parameterEarlier : parameter.key ∉ earlier.storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference
      ((CapacityQuery.model (extra + modulusBits N)).HiddenState × History))
    (legal : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (outcome : CapacityQuery.SourceOutcomeAt N (extra + modulusBits N))
    (leftRef rightRef : Reference.Index) :
    let width := extra + modulusBits N
    let storedSample := liftInput ctx width (FirstAccepted.cellRead sample)
    ExecutionState.referenceFiberSum ((code ctx width wires modulus sample parameter).execute
        (CapacityQuery.environment bounds) Reference state)
      (fun entry _ => (weightEarlier (entry.1.read (liftInput ctx width earlier)) *
        (if (Sampler.Capacity.split extra (modulusBits N) residueProposalCount
          (Runtime.sampleRead (entry.1.read storedSample))).2 = outcome.1 then 1 else 0)) *
        (if entry.1.read (FirstAccepted.cellRead (phaseRef ctx width)) = .bits outcome.2
          then 1 else 0)) leftRef rightRef =
      ExecutionState.referenceFiberSum state
        (fun entry _ => weightEarlier (entry.1.read earlier) *
          ((CapacityQuery.sourceDistribution input bounds outcome).toReal : ℂ))
        leftRef rightRef := by
  let width := extra + modulusBits N
  let trimmed := Sampler.Capacity.split extra (modulusBits N) residueProposalCount
  let oldAndSample := CInputRef.product (FirstAccepted.cellRead sample) earlier
  let weight := fun value : (CShape.product (Sampler.Capacity.SampleShape width) shape).Value =>
    weightEarlier value.second *
      (if (trimmed (Runtime.sampleRead value.first)).2 = outcome.1 then (1 : ℂ) else 0)
  have jointLaw := code_outcome_reference ctx width wires bounds modulus sample parameter
    oldAndSample weight state seeded outcome.2 leftRef rightRef
  have liftProd : liftInput ctx width oldAndSample =
      .product (liftInput ctx width (FirstAccepted.cellRead sample))
        (liftInput ctx width earlier) :=
    MeasurementCells.liftInput_product 2 _ _ (2 * width)
  rw [liftProd] at jointLaw
  refine jointLaw.trans ?_
  apply ExecutionState.referenceFiberSum_congr_on_positive
  intro entry positive _
  let factor := fun chosen : Fin (2 ^ residueSamplingBits N) =>
    (if chosen = outcome.1 then (1 : ℂ) else 0) *
      ((DeclaredSource.outcomePMF bounds (2 * width)
        (CapacityQuery.sourceBase input bounds chosen) outcome.2).toReal : ℂ)
  have sourcePoint := lower_point_weight
    (finiteUniformPMF (Fin (2 ^ residueSamplingBits N)))
    (fun chosen => DeclaredSource.outcomePMF bounds (2 * width)
      (CapacityQuery.sourceBase input bounds chosen)) outcome
  simp only [finiteUniformPMF_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast] at sourcePoint
  have sourceAverage :
      (∑ raw : Fin (2 ^ (residueProposalCount * width)),
        (((2 ^ (residueProposalCount * width) : Nat) : ℝ)⁻¹ : ℂ) *
          factor (trimmed raw).2) =
        ((CapacityQuery.sourceDistribution input bounds outcome).toReal : ℂ) := by
    refine (lower_average extra (modulusBits N) residueProposalCount factor).trans ?_
    simpa only [factor, Complex.ofReal_inv, residueSamplingBits,
      CapacityQuery.sourceDistribution] using sourcePoint
  refine Eq.trans ?_ (congrArg (fun probability => weightEarlier (entry.1.read earlier) *
    probability) sourceAverage)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro raw _
  let written := entry.1.write sample (.bits (Sampler.PackedSample.storedBits raw))
  let actual := Sampler.Capacity.drawnStore (model := CapacityQuery.model width)
    modulus sample parameter entry.1 raw
  have paramLaw := Sampler.Capacity.drawn_parameter (model := CapacityQuery.model width)
    input modulus sample parameter sampleFree entry.1 raw (legal entry positive)
  have selected : parameterBase (actual.read (FirstAccepted.cellRead parameter)) =
      CapacityQuery.sourceBase input bounds (trimmed raw).2 := Fin.ext paramLaw.1
  have kept : actual.read (FirstAccepted.cellRead sample) =
      .bits (Sampler.PackedSample.storedBits raw) :=
    (Sampler.Capacity.prepare_read_other (model := CapacityQuery.model width)
      modulus (FirstAccepted.cellRead sample) parameter (FirstAccepted.cellRead sample)
      parameterFree written).trans (Store.read_write_same entry.1 sample _)
  have keptEarlier : actual.read earlier = entry.1.read earlier :=
    Sampler.Capacity.drawn_read_other (model := CapacityQuery.model width)
      modulus sample parameter earlier sampleEarlier parameterEarlier entry.1 raw
  change (((2 ^ (residueProposalCount * width) : Nat) : ℝ)⁻¹ : ℂ) *
    ((weightEarlier (actual.read earlier) *
      (if (trimmed (Runtime.sampleRead (actual.read (FirstAccepted.cellRead sample)))).2 =
        outcome.1 then 1 else 0)) * ((DeclaredSource.outcomePMF bounds (2 * width)
          (parameterBase (actual.read (FirstAccepted.cellRead parameter))) outcome.2).toReal : ℂ)) =
    _
  rw [selected, kept, keptEarlier]
  simp only [sampleRead_stored, factor]
  ring

/-- The same actual execution samples the original source distribution for its legal modulus. -/
lemma code_source_point {N extra : Nat} (input : Input N)
    (bounds : RegisterBounds N (extra + modulusBits N))
    (ctx : RuntimeCtx .quantum) (wires : (CapacityQuery.layout (extra + modulusBits N)).wires =
      ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (extra + modulusBits N + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape (extra + modulusBits N)))
    (parameter : CWriteRef ctx (ParameterShape (extra + modulusBits N)))
    (sampleFree : sample.key ∉ modulus.storageKeys)
    (parameterFree : parameter.key ∉ (FirstAccepted.cellRead sample).storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference
      ((CapacityQuery.model (extra + modulusBits N)).HiddenState × History))
    (legal : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (outcome : CapacityQuery.SourceOutcomeAt N (extra + modulusBits N))
    (leftRef rightRef : Reference.Index) :
    let width := extra + modulusBits N
    let storedSample := liftInput ctx width (FirstAccepted.cellRead sample)
    ExecutionState.referenceFiberSum ((code ctx width wires modulus sample parameter).execute
        (CapacityQuery.environment bounds) Reference state)
      (fun entry _ => (if (Sampler.Capacity.split extra (modulusBits N) residueProposalCount
          (Runtime.sampleRead (entry.1.read storedSample))).2 = outcome.1 then 1 else 0) *
        (if entry.1.read (FirstAccepted.cellRead (phaseRef ctx width)) = .bits outcome.2
          then 1 else 0)) leftRef rightRef =
      ExecutionState.referenceFiberSum state
        (fun _ _ => ((CapacityQuery.sourceDistribution input bounds outcome).toReal : ℂ))
        leftRef rightRef := by
  let blank : CInputRef ctx (.fixedVector 0 .bit) := .fixedVector Fin.elim0
  have empty : blank.storageKeys = [] := rfl
  simpa only [one_mul] using code_source_weighted_point input bounds ctx wires modulus sample
    parameter sampleFree parameterFree blank (fun _ => 1) (by rw [empty]; simp)
    (by rw [empty]; simp) state legal seeded outcome leftRef rightRef

/-- The original sample and actual detector reading are read from the same complete final Store. -/
def sourceRead {N : Nat} (extra : Nat) (ctx : RuntimeCtx .quantum)
    (sample : CInputRef ctx (Sampler.Capacity.SampleShape (extra + modulusBits N)))
    (store : Store (post ctx (extra + modulusBits N))) :
    CapacityQuery.SourceOutcomeAt N (extra + modulusBits N) :=
  let width := extra + modulusBits N
  ((Sampler.Capacity.split extra (modulusBits N) residueProposalCount
    (Runtime.sampleRead (store.read (liftInput ctx width sample)))).2,
    Runtime.phaseRead (store.read (FirstAccepted.cellRead (phaseRef ctx width))))

private lemma samplePhase_indicator {A : Type} [DecidableEq A] {bits : Nat}
    (sample selected : A) (phase : (CShape.bits bits).Value) (outcome : Fin bits → Bool) :
    (if (sample, Runtime.phaseRead phase) = (selected, outcome) then (1 : ℂ) else 0) =
      (if sample = selected then 1 else 0) * (if phase = .bits outcome then 1 else 0) := by
  cases phase with
  | bits actual =>
    by_cases sameSample : sample = selected <;> by_cases samePhase : actual = outcome <;>
      simp [Runtime.phaseRead, Prod.mk.injEq, sameSample, samePhase]

private lemma sourceRead_indicator {N extra : Nat} {ctx : RuntimeCtx .quantum}
    (sample : CInputRef ctx (Sampler.Capacity.SampleShape (extra + modulusBits N)))
    (store : Store (post ctx (extra + modulusBits N)))
    (outcome : CapacityQuery.SourceOutcomeAt N (extra + modulusBits N)) :
    (if sourceRead extra ctx sample store = outcome then (1 : ℂ) else 0) =
      (if (Sampler.Capacity.split extra (modulusBits N) residueProposalCount
          (Runtime.sampleRead (store.read (liftInput ctx (extra + modulusBits N) sample)))).2 =
        outcome.1 then 1 else 0) *
      (if store.read (FirstAccepted.cellRead (phaseRef ctx (extra + modulusBits N))) =
        .bits outcome.2 then 1 else 0) :=
  samplePhase_indicator _ outcome.1 _ outcome.2

/-- The actual observation's trace-derived joint law is the original lower-width source. -/
lemma code_source_toPMF {N extra : Nat} (input : Input N)
    (bounds : RegisterBounds N (extra + modulusBits N))
    (ctx : RuntimeCtx .quantum) (wires : (CapacityQuery.layout (extra + modulusBits N)).wires =
      ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (extra + modulusBits N + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape (extra + modulusBits N)))
    (parameter : CWriteRef ctx (ParameterShape (extra + modulusBits N)))
    (sampleFree : sample.key ∉ modulus.storageKeys)
    (parameterFree : parameter.key ∉ (FirstAccepted.cellRead sample).storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference
      ((CapacityQuery.model (extra + modulusBits N)).HiddenState × History))
    (legal : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (normalized : state.IsNormalized) :
    let width := extra + modulusBits N
    let actual := code ctx width wires modulus sample parameter
    let environment := CapacityQuery.environment bounds
    ((actual.execute environment Reference state).toPMF
      ((actual.execute_mass environment Reference state).trans normalized)).map
        (fun entry => sourceRead extra ctx (FirstAccepted.cellRead sample) entry.1) =
      CapacityQuery.sourceDistribution input bounds := by
  dsimp only
  apply ExecutionState.toPMF_map_eq_of_referenceFiberSum state _ normalized _
  intro outcome leftRef rightRef
  simp only [sourceRead_indicator]
  exact code_source_point input bounds ctx wires modulus sample parameter
    sampleFree parameterFree state legal seeded outcome leftRef rightRef

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation
