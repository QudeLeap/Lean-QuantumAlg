/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation.Source
import all QuantumAlg.Core.Execution.Reference.Admission
import all QuantumAlg.Core.Execution.Reference.Support

/-!
# The actual measured Store keeps the source modulus and sampled parameter

On every positive measured block, the actual sampled parameter coincides
componentwise with the original trimmed draw. Measurement and paid bit
packing cannot create a block with a different retained parameter.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

private abbrev DataShape (width : Nat) :=
  CShape.product (Sampler.Capacity.SampleShape width)
    (.product (.unsignedWord (width + 1)) (ParameterShape width))

private def dataInput {width : Nat} {ctx : RuntimeCtx .quantum}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape width))
    (parameter : CWriteRef ctx (ParameterShape width)) : CInputRef ctx (DataShape width) :=
  .product (FirstAccepted.cellRead sample) (.product modulus (FirstAccepted.cellRead parameter))

/-- The kept actual data carries the original source modulus and both stored parameter fields. -/
def Coherent {N : Nat} (source : Input N) (extra : Nat)
    (data : (DataShape (extra + modulusBits N)).Value) : Prop :=
  let raw := Runtime.sampleRead data.first
  let trimmed := (Sampler.Capacity.split extra (modulusBits N) residueProposalCount raw).2
  let expected := parameterValue source trimmed
  let actual := data.second.second
  data.second.first.toNat = N ∧ actual.first.toNat = expected.first.toNat ∧
    actual.second.first.toBool = expected.second.first.toBool ∧
    actual.second.second.toNat = expected.second.second.toNat

private lemma drawn_coherent {N extra : Nat} (input : Input N)
    (ctx : RuntimeCtx .quantum)
    (modulus : CInputRef ctx (.unsignedWord (extra + modulusBits N + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape (extra + modulusBits N)))
    (parameter : CWriteRef ctx (ParameterShape (extra + modulusBits N)))
    (sampleFree : sample.key ∉ modulus.storageKeys)
    (parameterFree : parameter.key ∉ modulus.storageKeys)
    (distinct : parameter.key ∉ (FirstAccepted.cellRead sample).storageKeys)
    (store : Store ctx) (legal : (store.read modulus).toNat = N)
    (raw : Fin (2 ^ (residueProposalCount * (extra + modulusBits N)))) :
    Coherent input extra ((Sampler.Capacity.drawnStore
      (model := CapacityQuery.model (extra + modulusBits N)) modulus sample parameter
      store raw).read (dataInput modulus sample parameter)) := by
  let width := extra + modulusBits N
  let drawn := Sampler.Capacity.drawnStore (model := CapacityQuery.model width)
    modulus sample parameter store raw
  let written := store.write sample (.bits (Sampler.PackedSample.storedBits raw))
  have original := Sampler.Capacity.drawn_parameter (model := CapacityQuery.model width)
    input modulus sample parameter sampleFree store raw legal
  have readSample : drawn.read (FirstAccepted.cellRead sample) =
      .bits (Sampler.PackedSample.storedBits raw) :=
    (Sampler.Capacity.prepare_read_other (model := CapacityQuery.model width)
      modulus (FirstAccepted.cellRead sample) parameter (FirstAccepted.cellRead sample)
      distinct written).trans (Store.read_write_same store sample _)
  have readModulus : (drawn.read modulus).toNat = N :=
    (congrArg CShape.Value.toNat (Sampler.Capacity.drawn_read_other
      (model := CapacityQuery.model width) modulus sample parameter modulus
      sampleFree parameterFree store raw)).trans legal
  let expected := parameterValue input (Sampler.Capacity.split extra (modulusBits N)
    residueProposalCount (Runtime.sampleRead (drawn.read (FirstAccepted.cellRead sample)))).2
  let actual := drawn.read (FirstAccepted.cellRead parameter)
  change (drawn.read modulus).toNat = N ∧ actual.first.toNat = expected.first.toNat ∧
    actual.second.first.toBool = expected.second.first.toBool ∧
    actual.second.second.toNat = expected.second.second.toNat
  dsimp only [expected]
  rw [readSample, sampleRead_stored]
  exact ⟨readModulus, original⟩

private lemma referenceFiberSum_phase_partition {C : Type} [Fintype C]
    {R Reference : Register} {bits : Nat}
    (state : ExecutionState C (Register.prod R Reference))
    (phase : C → (CShape.bits bits).Value) (weight : C → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum state (fun entry _ => weight entry) left right =
      ∑ outcome : Fin bits → Bool, ExecutionState.referenceFiberSum state
        (fun entry _ => weight entry * (if phase entry = .bits outcome then 1 else 0))
        left right := by
  refine Eq.trans ?_ (ExecutionState.referenceFiberSum_sum state
    (fun (outcome : Fin bits → Bool) entry _ =>
      weight entry * (if phase entry = .bits outcome then 1 else 0))
    left right)
  apply congrArg (fun observed => ExecutionState.referenceFiberSum state observed left right)
  funext entry basis
  cases phase entry with
  | bits values =>
    simp only [← Finset.mul_sum, CShape.Value.bits.injEq, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_one]

/-- Every supported actual output preserves coherently the stored modulus and sampled parameter. -/
lemma code_output_coherent {N extra : Nat} (input : Input N)
    (bounds : RegisterBounds N (extra + modulusBits N))
    (ctx : RuntimeCtx .quantum) (wires : (CapacityQuery.layout (extra + modulusBits N)).wires =
      ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (extra + modulusBits N + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape (extra + modulusBits N)))
    (parameter : CWriteRef ctx (ParameterShape (extra + modulusBits N)))
    (sampleFree : sample.key ∉ modulus.storageKeys)
    (parameterFree : parameter.key ∉ modulus.storageKeys)
    (distinct : parameter.key ∉ (FirstAccepted.cellRead sample).storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference
      ((CapacityQuery.model (extra + modulusBits N)).HiddenState × History))
    (legal : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state) :
    let width := extra + modulusBits N
    let actual := (code ctx width wires modulus sample parameter).execute
      (CapacityQuery.environment bounds) Reference state
    ∀ entry, 0 < (actual.block entry).mass →
      Coherent input extra (entry.1.read
        (liftInput ctx width (dataInput modulus sample parameter))) := by
  let width := extra + modulusBits N
  let actual := (code ctx width wires modulus sample parameter).execute
    (CapacityQuery.environment bounds) Reference state
  let observed := dataInput modulus sample parameter
  let observedPost := liftInput ctx width observed
  let weight := fun value : (DataShape width).Value =>
    if Coherent input extra value then (0 : ℂ) else 1
  let phase := FirstAccepted.cellRead (phaseRef ctx width)
  have zeroPhase (outcome : Fin (2 * width) → Bool) (left right : Reference.Index) :
      ExecutionState.referenceFiberSum actual (fun entry _ => weight (entry.1.read observedPost) *
        (if entry.1.read phase = .bits outcome then 1 else 0)) left right = 0 := by
    refine (code_outcome_reference ctx width wires bounds modulus sample parameter
      observed weight state seeded outcome left right).trans ?_
    refine (ExecutionState.referenceFiberSum_congr_on_positive state _ (fun _ _ => 0)
      ?_ left right).trans ?_
    · intro entry positive _
      apply Finset.sum_eq_zero
      intro raw _
      have honest := drawn_coherent input ctx modulus sample parameter sampleFree parameterFree
        distinct entry.1 (legal entry positive) raw
      simp only [weight, observed, honest, ite_true, zero_mul, mul_zero]
    · simp only [ExecutionState.referenceFiberSum, zero_mul, Finset.sum_const_zero]
  apply ExecutionState.supported_of_reference_zero actual
    (fun entry => Coherent input extra (entry.1.read observedPost))
  intro left right
  refine (referenceFiberSum_phase_partition actual (fun entry => entry.1.read phase)
    (fun entry => weight (entry.1.read observedPost)) left right).trans ?_
  exact Finset.sum_eq_zero (fun outcome _ => zeroPhase outcome left right)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation
