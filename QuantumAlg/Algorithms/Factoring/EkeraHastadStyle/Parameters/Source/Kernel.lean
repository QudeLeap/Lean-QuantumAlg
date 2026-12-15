/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source.Runtime
import all QuantumAlg.Core.Execution.Reference.Support
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Execution.Random.Observation
import all QuantumAlg.Core.Execution.Random.Probability

/-!
# Original weighted-reference kernel of the actual borrowed-modulus source

The fixed draw writes the same original random bits and prepared parameter in
the same actual caller Store. A legal borrowed modulus is an input admission,
carried by every positive record.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.StoredSource

open Execution ClassicalRoutines ShorStyle.Canonical.Sampler
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable (oracle : OracleModel)

local notation "SamplerModel" => StoredTarget.targetModel oracle

variable {ctx : RuntimeCtx .quantum} (N : Nat)
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (output : CWriteRef ctx (ParameterShape N))

private abbrev DrawHistory (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (History : Type) := Store ctx × ((SamplerModel).HiddenState ×
      (History × (draw oracle N modulus output destination).Path))

private def drawStep {Path Next : Type} (step : Store ctx → Store ctx × Path)
    (record : Path → Next) (sampled : Store ctx) : Store ctx × Next :=
  let next := step sampled
  (next.1, record next.2)

private lemma drawStep_store {Path Next : Type} (step : Store ctx → Store ctx × Path)
    (record : Path → Next) (sampled : Store ctx) :
    (drawStep step record sampled).1 = (step sampled).1 := rfl

private def drawRecord (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    {History : Type}
    (entry : (Store ctx × ((SamplerModel).HiddenState × History)) ×
      Fin (2 ^ residueSamplingBits N)) :
    DrawHistory oracle N modulus output destination History :=
  let sampled := entry.1.1.write destination (.bits (PackedSample.storedBits entry.2))
  drawStep (parameterStep oracle N modulus (FirstAccepted.cellRead destination) output)
    (fun path => (entry.1.2.1, (entry.1.2.2, (
      (PackedSample.drawPathEquiv (model := SamplerModel) N destination).symm entry.2,
      path)))) sampled

/-- Exactly one uniform original sample is used by the actual scoped source. -/
lemma draw_execute (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (environment : (SamplerModel).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference ((SamplerModel).HiddenState × History)) :
    (draw oracle N modulus output destination).execute environment Reference state =
      @ExecutionState.mapClassical _ _ _ _ _ (Classical.decEq _)
        (Execution.uniformChoice state ⟨2 ^ residueSamplingBits N, Nat.two_pow_pos _⟩)
        (drawRecord oracle N modulus output destination) := by
  unfold draw
  rw [Circuit.execute_seq, PackedSample.packedSample_draw_execute, parameter_execute]
  simp only [State.mapHistory, ExecutionState.executionState_mapClassical_comp_instances,
    Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Each actual source draw stores its original complete parameter for the next batch stage. -/
lemma draw_parameter_store (input : Input N)
    (destination : CWriteRef ctx (.bits (residueSamplingBits N))) (store : Store ctx)
    (readModulus : (store.read modulus).toNat = N)
    (free : destination.key ∉ modulus.storageKeys) (choice : Fin (2 ^ residueSamplingBits N)) :
    let sampled := store.write destination (.bits (PackedSample.storedBits choice))
    (parameterStep oracle N modulus (FirstAccepted.cellRead destination) output sampled).1 =
      sampled.write output (parameterValue input choice) := by
  intro sampled
  have actual := Store.read_write_of_not_mem_storageKeys store destination
    (.bits (PackedSample.storedBits choice)) modulus free
  exact parameter_store oracle N modulus (FirstAccepted.cellRead destination) output input sampled
    ((congrArg CShape.Value.toNat actual).trans readModulus) choice
    (Store.read_write_same store destination (.bits (PackedSample.storedBits choice)))

private lemma supported_uniform_input {C D : Type} [Fintype C] [Fintype D] {R : Register}
    (state : ExecutionState C R) (count : ℕ+) (update : C × Fin count → D) (result : D)
    (active : 0 < ((@ExecutionState.mapClassical _ _ _ _ _ (Classical.decEq _)
      (Execution.uniformChoice state count) update).block result).mass) :
    ∃ entry, update entry = result ∧ 0 < (state.block entry.1).mass := by
  obtain ⟨entry, recorded, supported⟩ :=
    (@ExecutionState.mapClassical_block_mass_pos_iff _ _ _ _ (Classical.decEq _) _
      (Execution.uniformChoice state count) update result).mp active
  refine ⟨entry, recorded, ?_⟩
  have actualMass := Execution.uniformChoice_block_mass state count entry.1 entry.2
  by_contra absent
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (count : ℝ)⁻¹ by positivity) (le_of_not_gt absent))) (actualMass ▸ supported)

private def ChoiceReads (input : Input N)
    (destination : CWriteRef ctx (.bits (residueSamplingBits N))) (store : Store ctx) : Prop :=
  (store.read modulus).toNat = N ∧
    ∃ choice : Fin (2 ^ residueSamplingBits N),
      store.read (FirstAccepted.cellRead destination) = .bits (PackedSample.storedBits choice) ∧
      store.read (FirstAccepted.cellRead output) = parameterValue input choice

private lemma draw_record_reads (input : Input N)
    (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (drawFree : destination.key ∉ modulus.storageKeys) (outFree : output.key ∉ modulus.storageKeys)
    (store : Store ctx) (readModulus : (store.read modulus).toNat = N)
    (choice : Fin (2 ^ residueSamplingBits N)) :
    let sampled := store.write destination (.bits (PackedSample.storedBits choice))
    ChoiceReads N modulus output input destination
      (parameterStep oracle N modulus (FirstAccepted.cellRead destination) output sampled).1 := by
  intro sampled
  have record := draw_parameter_store oracle N modulus output input destination store readModulus
    drawFree choice
  rw [record]
  have separate : output.key ≠ destination.key := by
    intro same
    have impossible := CStorageRef.storageRef_shape_eq_of_key output.toCStorageRef
      destination.toCStorageRef same
    cases impossible
  exact ⟨(congrArg CShape.Value.toNat
      ((Store.read_write_of_not_mem_storageKeys sampled output _ modulus outFree).trans
        (Store.read_write_of_not_mem_storageKeys store destination _ modulus drawFree))).trans
      readModulus,
    ⟨choice, (Store.read_write_other sampled output destination.toCStorageRef _
      separate).trans (Store.read_write_same store destination _),
      Store.read_write_same sampled output _⟩⟩

private lemma uniform_map_positive {C D : Type} [Fintype C] [Fintype D] {R : Register}
    (state : ExecutionState C R) (count : ℕ+) (update : C × Fin count → D)
    (actual : ExecutionState D R)
    (equation : actual = @ExecutionState.mapClassical _ _ _ _ _ (Classical.decEq _)
      (Execution.uniformChoice state count) update)
    (condition : D → Prop)
    (preserved : ∀ entry, 0 < (state.block entry.1).mass → condition (update entry)) :
    ∀ result, 0 < (actual.block result).mass → condition result := by
  intro result active
  have mapped := equation ▸ active
  obtain ⟨entry, recorded, supported⟩ := supported_uniform_input state count update result mapped
  exact recorded ▸ preserved entry supported

private abbrev drawCount := (⟨2 ^ residueSamplingBits N, Nat.two_pow_pos _⟩ : ℕ+)

private lemma draw_record_store
    (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    {History : Type}
    (entry : (Store ctx × ((SamplerModel).HiddenState × History)) × Fin (drawCount N)) :
    (drawRecord oracle N modulus output destination entry).1 =
      (parameterStep oracle N modulus (FirstAccepted.cellRead destination) output
        (entry.1.1.write destination (.bits (PackedSample.storedBits entry.2)))).1 := by
  unfold drawRecord
  exact drawStep_store _ _ _

private lemma draw_update_reads (input : Input N)
    (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (drawFree : destination.key ∉ modulus.storageKeys) (outFree : output.key ∉ modulus.storageKeys)
    {History : Type}
    (entry : (Store ctx × ((SamplerModel).HiddenState × History)) × Fin (drawCount N))
    (admitted : (entry.1.1.read modulus).toNat = N) :
    ChoiceReads N modulus output input destination
      (drawRecord oracle N modulus output destination entry).1 := by
  rw [draw_record_store]
  exact draw_record_reads oracle N modulus output input destination drawFree outFree
    entry.1.1 admitted entry.2

/-- Every positive source record keeps the bits and parameter of the same actual finite draw. -/
lemma draw_supported_choice (input : Input N)
    (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (drawFree : destination.key ∉ modulus.storageKeys) (outFree : output.key ∉ modulus.storageKeys)
    (environment : (SamplerModel).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference ((SamplerModel).HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (result : DrawHistory oracle N modulus output destination History)
    (positive : 0 < (((draw oracle N modulus output destination).execute
      environment Reference state).block result).mass) :
    ChoiceReads N modulus output input destination result.1 := by
  let actual := (draw oracle N modulus output destination).execute environment Reference state
  let condition (saved : DrawHistory oracle N modulus output destination History) :=
    ChoiceReads N modulus output input destination saved.1
  let update : (Store ctx × ((SamplerModel).HiddenState × History)) × Fin (drawCount N) →
      DrawHistory oracle N modulus output destination History :=
    drawRecord oracle N modulus output destination
  have kept (entry : (Store ctx × ((SamplerModel).HiddenState × History)) × Fin (drawCount N))
      (active : 0 < (state.block entry.1).mass) : condition (update entry) :=
    draw_update_reads oracle N modulus output input destination drawFree outFree entry
      (admitted entry.1 active)
  have executed := draw_execute oracle N modulus output destination environment Reference state
  exact uniform_map_positive state (drawCount N) update actual executed condition kept result
    positive

/-- Positive source results supply the actual modulus and the original prepared parameter. -/
lemma draw_supported (input : Input N)
    (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (drawFree : destination.key ∉ modulus.storageKeys) (outFree : output.key ∉ modulus.storageKeys)
    (environment : (SamplerModel).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference ((SamplerModel).HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N) :
    let drawn := (draw oracle N modulus output destination).execute environment Reference state
    ∀ result, 0 < (drawn.block result).mass →
      (result.1.read modulus).toNat = N ∧
        ∃ choice : Fin (2 ^ residueSamplingBits N),
          result.1.read (FirstAccepted.cellRead output) = parameterValue input choice := by
  intro drawn result active
  obtain ⟨kept, choice, _, value⟩ := draw_supported_choice oracle N modulus output input destination
    drawFree outFree environment Reference state admitted result active
  exact ⟨kept, choice, value⟩

/-- The original uniform source and packed parameter write act on the complete caller Store. -/
def sourceKernel (input : Input N) (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (weight : Store ctx → ℂ) (stored : Store ctx) : ℂ :=
  ∑ choice : Fin (2 ^ residueSamplingBits N),
    (((2 ^ residueSamplingBits N : Nat) : ℝ)⁻¹ : ℂ) *
      weight ((stored.write destination (.bits (PackedSample.storedBits choice))).write
        output (parameterValue input choice))

/-- The real prepared source transports each reference coefficient by its original draw. -/
lemma draw_reference_kernel (input : Input N)
    (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (drawFree : destination.key ∉ modulus.storageKeys)
    (environment : (SamplerModel).Environment) {Reference : Register}
    {History : Type} [Fintype History]
    (state : State ctx Reference ((SamplerModel).HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (weight : Store ctx → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
        ((draw oracle N modulus output destination).execute environment Reference state)
        (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => sourceKernel N output input destination weight entry.1) left right := by
  rw [draw_execute]
  refine (ExecutionState.referenceFiberSum_mapClassical (decision := Classical.decEq _) _
    (drawRecord oracle N modulus output destination) _ left right).trans ?_
  let count : ℕ+ := ⟨2 ^ residueSamplingBits N, Nat.two_pow_pos _⟩
  refine (Execution.referenceFiberSum_uniformChoice state count
    (fun entry _ => weight (drawRecord oracle N modulus output destination entry).1)
    left right).trans ?_
  apply ExecutionState.referenceFiberSum_congr_on_positive state _ _
  intro entry active _
  unfold sourceKernel
  apply Finset.sum_congr rfl
  intro choice _
  have original := draw_record_store oracle N modulus output destination (History := History)
    (entry, choice)
  have prepared := draw_parameter_store oracle N modulus output input destination
    entry.1 (admitted entry active) drawFree choice
  have recorded := original.trans prepared
  refine (congrArg (fun saved => (((count : ℝ)⁻¹ : ℝ) : ℂ) * weight saved) recorded).trans ?_
  rw [Complex.ofReal_inv]
  rfl


end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.StoredSource
