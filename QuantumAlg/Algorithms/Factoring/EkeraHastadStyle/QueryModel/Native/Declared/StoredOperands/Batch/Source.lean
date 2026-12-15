/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source.Kernel
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Frame
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Semantics

/-!
# First retained source on the actual borrowed modulus

The original two retained cells are allocated before the real uniform draw.
Every initial Store and reference entry receives the original source kernel.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Declared.Batch ShorStyle.Canonical.Sampler

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (base : RuntimeCtx .quantum) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

private lemma newSample_separate : (Retained.sampleRef base N).key ∉
    (retainedModulus base N modulus).storageKeys := by
  let prior := modulus.underRetained base.canonicalFreshKey (.bits (residueSamplingBits N))
    base.canonicalFreshKey_fresh
  change base.canonicalFreshKey ∉
    (prior.underRetained (Retained.sampleContext base N).canonicalFreshKey
      (ParameterShape N) (Retained.sampleContext base N).canonicalFreshKey_fresh).storageKeys
  exact (congrArg (fun keys : List StorageKey => base.canonicalFreshKey ∉ keys)
    (CInputRef.storageKeys_underRetained prior (Retained.sampleContext base N).canonicalFreshKey
      (ParameterShape N) (Retained.sampleContext base N).canonicalFreshKey_fresh)).mpr
    (CInputRef.fresh_not_mem_storageKeys_underRetained modulus base.canonicalFreshKey
      (.bits (residueSamplingBits N)) base.canonicalFreshKey_fresh)

/-- The first native sampler has the original uniform kernel on the complete caller Store. -/
lemma batchSource_reference {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((model N).HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (weight : Store (sourceContext base N) → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((batchSource base N modulus).execute (sourceEnvironment input) Reference state)
      (fun entry _ => weight entry.1) left right =
    ExecutionState.referenceFiberSum state
      (fun entry _ => ∑ value : Fin (2 ^ residueSamplingBits N),
        (((2 ^ residueSamplingBits N : Nat) : ℝ)⁻¹ : ℂ) *
          weight (Retained.resultStore input.samplerInput entry.1 value)) left right := by
  let environment := sourceEnvironment input
  let source := Retained.sampleRef base N
  let parameter := Retained.parameterRef base N
  let allocate := Retained.allocation (model := model N) base N
  let live : CInputRef (Retained.context base N) (.unsignedWord (arithmeticBits N + 1)) :=
    retainedModulus base N modulus
  let sample := StoredSource.draw (paidOracle N) N live parameter source
  let extended := allocate.execute environment Reference state
  let update := fun entry : Store base × ((model N).HiddenState × History) =>
    (Retained.pushStore N entry.1, (entry.2.1, (entry.2.2, ((), ()))))
  have allocation : extended = state.mapClassical update :=
    Retained.samplerRetained_allocation_execute (model := model N) (environment := environment)
      base N Reference state
  have supported : ∀ entry, 0 < (extended.block entry).mass →
      (entry.1.read live).toNat = N := by
    intro entry positive
    rw [allocation] at positive
    obtain ⟨original, recorded, oldMass⟩ :=
      (ExecutionState.mapClassical_block_mass_pos_iff state update entry).mp positive
    have kept := Retained.pushStore_read_liftInput (N := N) original.1 modulus
    have aligned := congrArg Prod.fst recorded
    exact (congrArg CShape.Value.toNat
      ((congrArg (fun store => store.read live) aligned).symm.trans kept)).trans
      (admitted original oldMass)
  refine (Circuit.referenceFiberSum_execute_seq allocate sample environment state weight
    left right).trans ?_
  have original := StoredSource.draw_reference_kernel (paidOracle N) N
    live parameter input source (newSample_separate base N modulus)
    environment extended supported weight left right
  refine original.trans ?_
  let kernel := StoredSource.sourceKernel N parameter input source weight
  have mapped := congrArg (fun result : State (Retained.context base N) Reference
    ((model N).HiddenState × (History × allocate.Path)) =>
      ExecutionState.referenceFiberSum result (fun entry _ => kernel entry.1) left right) allocation
  exact mapped.trans (ExecutionState.referenceFiberSum_mapClassical state update
    (fun entry _ => kernel entry.1) left right)

/-- The initial draw preserves earlier caller reads and produces the original source law. -/
lemma batchSource_input_reference {shape : CShape} (observed : CInputRef base shape)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((model N).HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (weight : shape.Value → (ParameterShape N).Value →
      (CShape.bits (residueSamplingBits N)).Value → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((batchSource base N modulus).execute (sourceEnvironment input) Reference state)
      (fun entry _ => weight (entry.1.read (Retained.liftInput (N := N) observed))
        (entry.1.read (.storage (Retained.parameterRef base N).toCStorageRef))
        (entry.1.read (.storage (Retained.sampleRef base N).toCStorageRef))) left right =
    ExecutionState.referenceFiberSum state
      (fun entry _ => ∑ value : Fin (2 ^ residueSamplingBits N),
        (((2 ^ residueSamplingBits N : Nat) : ℝ)⁻¹ : ℂ) *
          weight (entry.1.read observed) (parameterValue input value)
            (.bits (PackedSample.storedBits value))) left right := by
  refine (batchSource_reference base N modulus input state admitted
    (fun store => weight (store.read (Retained.liftInput (N := N) observed))
      (store.read (.storage (Retained.parameterRef base N).toCStorageRef))
      (store.read (.storage (Retained.sampleRef base N).toCStorageRef))) left right).trans ?_
  apply congrArg (fun observe => ExecutionState.referenceFiberSum state observe left right)
  funext entry _
  apply Finset.sum_congr rfl
  intro value _
  let result := Retained.resultStore input.samplerInput entry.1 value
  let parameter := Retained.parameterRef base N
  let source := Retained.sampleRef base N
  change (((2 ^ residueSamplingBits N : Nat) : ℝ)⁻¹ : ℂ) *
    weight (result.read (Retained.liftInput observed))
      (result.read (ClassicalRoutines.FirstAccepted.cellRead parameter))
      (result.read (ClassicalRoutines.FirstAccepted.cellRead source)) = _
  rw [Retained.resultStore_read_liftInput input.samplerInput entry.1 value observed,
    Retained.samplerRetained_resultStore_parameter input.samplerInput entry.1 value,
    Retained.samplerRetained_resultStore_sample input.samplerInput entry.1 value]
  rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
