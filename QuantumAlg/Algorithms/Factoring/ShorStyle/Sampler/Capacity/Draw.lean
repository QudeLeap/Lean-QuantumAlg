/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Closed
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.PackedSample
import all QuantumAlg.Components.Classical.Model.BitWord.Random.Indexed
import all QuantumAlg.Core.Execution.Random.Observation
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Basis.Seeded.Classical

/-!
# Uniform Reference matrix law for the actual capacity sampler

The actual paid draw has the finite uniform kernel. Each recorded capacity
word enters the same paid sampler and writes its own retained parameter.
The sampled base carries the original trimmed proposal rather than a new
draw or a choice made outside execution.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat} {environment : model.Environment}

/-- The true stored draw enters the same native parameter preparation on each input block. -/
def drawnStore (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (SampleShape width)) (output : CWriteRef ctx (ParameterShape width))
    (store : Store ctx) (raw : Fin (2 ^ (residueProposalCount * width))) : Store ctx :=
  prepareStore (model := model) modulus (FirstAccepted.cellRead sample) output
    (store.write sample (.bits (PackedSample.storedBits raw)))

private lemma random_prepared_stores
    (sample : CWriteRef ctx (SampleShape width)) (body : Circuit model ctx ctx)
    (update : Store ctx → Store ctx)
    (law : ∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
      ((body.execute environment Reference state).mapClassical fun entry => entry.1) =
        state.mapClassical (fun entry => update entry.1))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (((Circuit.seq (BitWord.Random.code (execution := model) sample) body).execute
      environment Reference state).mapClassical fun entry => entry.1) =
      (uniformChoice state ⟨2 ^ (residueProposalCount * width), Nat.two_pow_pos _⟩).mapClassical
        (fun entry =>
          update (entry.1.1.write sample (.bits (PackedSample.storedBits entry.2)))) := by
  let actual := fun entry : (Store ctx × (model.HiddenState × History)) ×
      (SampleShape width).Value => update (entry.1.1.write sample entry.2)
  rw [Circuit.execute_seq]
  simp only [State.mapHistory]
  rw [ExecutionState.executionState_mapClassical_comp_instances]
  change ((body.execute environment Reference
    ((BitWord.Random.code (execution := model) sample).execute environment Reference
      state)).mapClassical fun entry => entry.1) = _
  rw [law, BitWord.Random.randomCode_execute,
    ExecutionState.executionState_mapClassical_comp_instances]
  refine (BitWord.Random.randomKernel_map_indexed state (residueProposalCount * width)
    actual).trans ?_
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  exact congrArg (fun value => update (entry.1.1.write sample value))
    (PackedSample.decoded_sample (residueProposalCount * width) entry.2)

/-- Actual random and preparation stages give the full quantum density for each caller Store. -/
lemma draw_stores (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (SampleShape width)) (output : CWriteRef ctx (ParameterShape width))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (((draw (model := model) modulus sample output).execute environment Reference
      state).mapClassical fun entry => entry.1) =
      (uniformChoice state ⟨2 ^ (residueProposalCount * width), Nat.two_pow_pos _⟩).mapClassical
        (fun entry => drawnStore (model := model) modulus sample output entry.1.1 entry.2) :=
  random_prepared_stores (environment := environment) sample
    (prepare (model := model) modulus (FirstAccepted.cellRead sample) output)
    (prepareStore (model := model) modulus (FirstAccepted.cellRead sample) output)
    (prepare_stores modulus (FirstAccepted.cellRead sample) output) Reference state

/-- The actual sampler's stored output and every Reference entry share the same uniform draw. -/
lemma draw_reference (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (SampleShape width)) (output : CWriteRef ctx (ParameterShape width))
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (observe : Store ctx → ctx.register.Index → ℂ) (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((draw (model := model) modulus sample output).execute environment Reference state)
      (fun entry basis => observe entry.1 basis) leftRef rightRef =
      ExecutionState.referenceFiberSum state (fun entry basis =>
        ∑ raw : Fin (2 ^ (residueProposalCount * width)),
          (((2 ^ (residueProposalCount * width) : Nat) : ℝ)⁻¹ : ℂ) *
            observe (drawnStore (model := model) modulus sample output entry.1 raw) basis)
        leftRef rightRef := by
  let executed := (draw (model := model) modulus sample output).execute environment Reference state
  refine (ExecutionState.referenceFiberSum_mapClassical (decision := inferInstance)
    executed (fun entry => entry.1) observe leftRef rightRef).symm.trans ?_
  rw [draw_stores modulus sample output Reference state]
  simp only [ExecutionState.referenceFiberSum_mapClassical]
  let count : ℕ+ := ⟨2 ^ (residueProposalCount * width), Nat.two_pow_pos _⟩
  refine (referenceFiberSum_uniformChoice state count
    (fun entry basis => observe
      (drawnStore (model := model) modulus sample output entry.1.1 entry.2) basis)
    leftRef rightRef).trans ?_
  have coefficient : (((count : ℝ)⁻¹ : ℝ) : ℂ) =
      (((2 ^ (residueProposalCount * width) : Nat) : ℝ)⁻¹ : ℂ) := by
    rw [Complex.ofReal_inv]
    exact congrArg (fun number : ℝ => (number : ℂ)⁻¹)
      (show (count : ℝ) = ((2 ^ (residueProposalCount * width) : Nat) : ℝ) from rfl)
  apply congrArg (fun observe : (Store ctx × (model.HiddenState × History)) →
    ctx.register.Index → ℂ => ExecutionState.referenceFiberSum state observe leftRef rightRef)
  funext entry basis
  apply Finset.sum_congr rfl
  intro raw _
  exact congrArg
    (fun scalar : ℂ => scalar *
      observe (drawnStore (model := model) modulus sample output entry.1 raw) basis)
    coefficient

omit [BitWord.Selected model] in
private lemma uniform_store_seeded {Reference : Register} {Before After : Type}
    [Fintype Before] [Fintype After] (seed : ctx.register.Index)
    (state : State ctx Reference Before) (sampled : State ctx Reference After)
    (seeded : BasisSeeded.Holds seed state) (count : ℕ+)
    (update : Store ctx → Fin count → Store ctx)
    (stores : (sampled.mapClassical fun entry => entry.1) =
      (uniformChoice state count).mapClassical (fun entry => update entry.1.1 entry.2)) :
    BasisSeeded.Holds seed sampled := by
  intro finalStore left right leftRef rightRef
  by_cases supported : left = seed ∧ right = seed
  · obtain ⟨rfl, rfl⟩ := supported
    exact (ite_eq_left ⟨rfl, rfl⟩).symm
  · refine Eq.trans ?_ (ite_eq_right supported).symm
    have grouped := BasisSeeded.sampledMap_store_matrix state count update (fun _ => ()) finalStore
    rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
      at grouped
    have executed := congrArg
      (fun result : ExecutionState (Store ctx) (Register.prod ctx.register Reference) =>
        (result.block finalStore).matrix) stores
    have actual := (BasisSeeded.store_matrix sampled finalStore).symm.trans
      (executed.trans grouped)
    refine (congrArg (fun matrix : HilbertOperator (Register.prod ctx.register Reference) =>
      matrix (left, leftRef) (right, rightRef)) actual).trans ?_
    have absent (original : Store ctx) :
        ((state.mapClassical (fun entry => entry.1)).block original).matrix
            (left, leftRef) (right, rightRef) = 0 :=
      (congrArg (fun matrix : HilbertOperator (Register.prod ctx.register Reference) =>
        matrix (left, leftRef) (right, rightRef)) (BasisSeeded.store_matrix state original)).trans
          ((seeded original left right leftRef rightRef).trans (ite_eq_right supported))
    simp only [Matrix.sum_apply, Matrix.ite_apply, Matrix.smul_apply, Matrix.zero_apply, absent,
      smul_zero, ite_self, Finset.sum_const_zero]

/-- No actual uniform draw or paid parameter step changes the physical zero bank. -/
lemma draw_seeded (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (SampleShape width)) (output : CWriteRef ctx (ParameterShape width))
    (seed : ctx.register.Index) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (seeded : BasisSeeded.Holds seed state) :
    BasisSeeded.Holds seed
      ((draw (model := model) modulus sample output).execute environment Reference state) :=
  uniform_store_seeded seed state _ seeded ⟨2 ^ (residueProposalCount * width), Nat.two_pow_pos _⟩
    (drawnStore (model := model) modulus sample output)
    (draw_stores (environment := environment) modulus sample output Reference state)

/-- The actual draw writes the exact base and factor fields of the original trimmed outcome. -/
lemma drawn_parameter {N extra : Nat} (source : Input N)
    (modulus : CInputRef ctx (.unsignedWord (extra + modulusBits N + 1)))
    (sample : CWriteRef ctx (SampleShape (extra + modulusBits N)))
    (output : CWriteRef ctx (ParameterShape (extra + modulusBits N)))
    (sampleFree : sample.key ∉ modulus.storageKeys)
    (store : Store ctx) (raw : Fin (2 ^ (residueProposalCount * (extra + modulusBits N))))
    (storedModulus : (store.read modulus).toNat = N) :
    let actual := (drawnStore (model := model) modulus sample output store raw).read
      (FirstAccepted.cellRead output)
    let expected := parameterValue source (split extra (modulusBits N) residueProposalCount raw).2
    actual.first.toNat = expected.first.toNat ∧
      actual.second.first.toBool = expected.second.first.toBool ∧
      actual.second.second.toNat = expected.second.second.toNat :=
  prepare_parameter (model := model) source modulus (FirstAccepted.cellRead sample) output
    (store.write sample (.bits (PackedSample.storedBits raw))) raw
    ((congrArg CShape.Value.toNat (Store.read_write_of_not_mem_storageKeys store sample
      (.bits (PackedSample.storedBits raw)) modulus sampleFree)).trans storedModulus)
    (Store.read_write_same store sample (.bits (PackedSample.storedBits raw)))

/-- Every disjoint pre-existing read survives both the paid draw and the actual sampler frame. -/
lemma drawn_read_other (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (SampleShape width)) (output : CWriteRef ctx (ParameterShape width))
    {shape : CShape} (observed : CInputRef ctx shape)
    (drawFree : sample.key ∉ observed.storageKeys)
    (outputFree : output.key ∉ observed.storageKeys)
    (store : Store ctx) (raw : Fin (2 ^ (residueProposalCount * width))) :
    (drawnStore (model := model) modulus sample output store raw).read observed =
      store.read observed :=
  (prepare_read_other (model := model) modulus (FirstAccepted.cellRead sample) output
    observed outputFree (store.write sample (.bits (PackedSample.storedBits raw)))).trans
    (Store.read_write_of_not_mem_storageKeys store sample (.bits (PackedSample.storedBits raw))
      observed drawFree)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity
