/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation.Source
import all QuantumAlg.Core.Execution.Reference.Probability.Kernel

/-!
# Actual observations conditioned on an earlier caller read

The incoming selector stays live through measurement. Conditional on all
older data, the fresh draw and its genuine phase readout have the original
joint source law. The proof applies to mixed inputs with arbitrary Reference.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma paired_indicator {A B : Type} [DecidableEq A] [DecidableEq B]
    (first selectedFirst : A) (second selectedSecond : B) :
    (if (first, second) = (selectedFirst, selectedSecond) then (1 : ℂ) else 0) =
      (if first = selectedFirst then 1 else 0) * (if second = selectedSecond then 1 else 0) := by
  by_cases sameFirst : first = selectedFirst <;> by_cases sameSecond : second = selectedSecond <;>
    simp [sameFirst, sameSecond]

private lemma paired_probability {A B : Type} [DecidableEq A]
    [Finite A] [Finite B] (source : PMF B) (first selectedFirst : A) (selectedSecond : B) :
    (((source.map fun second => (first, second)) (selectedFirst, selectedSecond)).toReal : ℂ) =
      (if first = selectedFirst then 1 else 0) * ((source selectedSecond).toReal : ℂ) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let weight := fun pair : A × B => if pair = (selectedFirst, selectedSecond) then (1 : ℂ) else 0
  refine (PMF.sum_toReal_indicator (source.map fun second => (first, second))
    (selectedFirst, selectedSecond)).symm.trans ?_
  refine (PMF.sum_map_toReal_mul source (fun second => (first, second)) weight).trans ?_
  simp only [weight, paired_indicator]
  calc
    _ = ∑ value, (if first = selectedFirst then (1 : ℂ) else 0) *
        (((source value).toReal : ℂ) * (if value = selectedSecond then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro value _
          exact mul_left_comm _ _ _
    _ = _ := by rw [← Finset.mul_sum, PMF.sum_toReal_indicator]

/-- The real observed sample and phase are a fresh draw conditional on an arbitrary older read. -/
lemma code_source_with_earlier_toPMF {N extra : Nat} (input : Input N)
    (bounds : RegisterBounds N (extra + modulusBits N))
    (ctx : RuntimeCtx .quantum) (wires : (CapacityQuery.layout (extra + modulusBits N)).wires =
      ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (extra + modulusBits N + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape (extra + modulusBits N)))
    (parameter : CWriteRef ctx (ParameterShape (extra + modulusBits N)))
    (sampleFree : sample.key ∉ modulus.storageKeys)
    (parameterFree : parameter.key ∉ (FirstAccepted.cellRead sample).storageKeys)
    {shape : CShape} (earlier : CInputRef ctx shape)
    (sampleEarlier : sample.key ∉ earlier.storageKeys)
    (parameterEarlier : parameter.key ∉ earlier.storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model (extra + modulusBits N)).HiddenState ×
      History))
    (legal : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (normalized : state.IsNormalized) :
    let width := extra + modulusBits N
    let actual := code ctx width wires modulus sample parameter
    let environment := CapacityQuery.environment bounds
    ((actual.execute environment Reference state).toPMF
      ((actual.execute_mass environment Reference state).trans normalized)).map
        (fun entry => (entry.1.read (liftInput ctx width earlier),
          sourceRead extra ctx (FirstAccepted.cellRead sample) entry.1)) =
      (state.toPMF normalized).bind (fun entry =>
        (CapacityQuery.sourceDistribution input bounds).map
          (fun outcome => (entry.1.read earlier, outcome))) := by
  dsimp only
  apply ExecutionState.toPMF_map_eq_bind_of_referenceFiberSum state _ normalized _ _ _
  rintro ⟨older, outcome⟩ left right
  simp only [paired_probability]
  refine Eq.trans ?_ (code_source_weighted_point input bounds ctx wires modulus sample parameter
    sampleFree
    parameterFree earlier (fun value => if value = older then 1 else 0)
    sampleEarlier parameterEarlier state legal seeded outcome left right)
  let width := extra + modulusBits N
  let actual := (code ctx width wires modulus sample parameter).execute
    (CapacityQuery.environment bounds) Reference state
  apply congrArg (fun weight => ExecutionState.referenceFiberSum actual weight left right)
  funext entry basis
  let old := entry.1.read (liftInput ctx width earlier)
  let fresh := sourceRead extra ctx (FirstAccepted.cellRead sample) entry.1
  by_cases sameOlder : old = older
  · rw [ite_eq_left sameOlder, one_mul]
    have point := sourceRead_indicator (FirstAccepted.cellRead sample) entry.1 outcome
    by_cases sameFresh : fresh = outcome
    · rw [ite_eq_left (Prod.ext sameOlder sameFresh)]
      exact (ite_eq_left sameFresh).symm.trans point
    · have different : (old, fresh) ≠ (older, outcome) :=
        fun same => sameFresh (congrArg Prod.snd same)
      rw [ite_eq_right different]
      exact (ite_eq_right sameFresh).symm.trans point
  · have different : (old, fresh) ≠ (older, outcome) :=
      fun same => sameOlder (congrArg Prod.fst same)
    rw [ite_eq_right different, ite_eq_right sameOlder, zero_mul, zero_mul]

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation
