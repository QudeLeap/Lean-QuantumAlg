/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Source.Distribution

/-!
# Source distributions and borrowed-read validity at actual recovery entry

The joint reference law gives the original source PMF. It also excludes
every positive record that fails the borrowed-modulus admission required
by the same actual ensuing recovery.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Declared.Batch

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

private lemma sourceLaw_and_modulus {origin : RuntimeCtx .quantum}
    (sampler : Circuit (model N) origin (Batch.context base noQuantum N))
    (previous : CInputRef origin (.unsignedWord (arithmeticBits N + 1)))
    {Reference : Register} {History : Type} [Fintype History]
    (state : State origin Reference ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read previous).toNat = N)
    (joint : ∀ (weight : (CShape.unsignedWord (arithmeticBits N + 1)).Value →
        (resultShape N).Value → ℂ) (left right : Reference.Index),
      ExecutionState.referenceFiberSum (sampler.execute (sourceEnvironment input) Reference state)
        (fun entry _ => weight (entry.1.read (bankModulus base noQuantum N modulus))
          (entry.1.read (sourceRead base noQuantum N))) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => ∑ output : (resultShape N).Value,
          ((sourceDistribution input output).toReal : ℂ) *
            weight (entry.1.read previous) output) left right) :
    let final := sampler.execute (sourceEnvironment input) Reference state
    (final.toPMF ((sampler.execute_mass (sourceEnvironment input) Reference state).trans
      normalized)).map (fun entry => entry.1.read (sourceRead base noQuantum N)) =
        sourceDistribution input ∧
      ∀ entry, 0 < (final.block entry).mass →
        (entry.1.read (bankModulus base noQuantum N modulus)).toNat = N := by
  classical
  let final := sampler.execute (sourceEnvironment input) Reference state
  constructor
  · refine ExecutionState.toPMF_map_eq_of_referenceFiberSum state final normalized
      ((sampler.execute_mass (sourceEnvironment input) Reference state).trans normalized)
      (fun record => record.1.read (sourceRead base noQuantum N)) (sourceDistribution input) ?_
    intro selected left right
    refine (joint (fun _ output => if output = selected then 1 else 0) left right).trans ?_
    exact congrArg (fun scalar : ℂ =>
      ExecutionState.referenceFiberSum state (fun _ _ => scalar) left right)
      (PMF.sum_toReal_indicator (sourceDistribution input) selected)
  · refine ExecutionState.supported_of_reference_zero final
      (fun entry => (entry.1.read (bankModulus base noQuantum N modulus)).toNat = N) ?_
    intro left right
    refine (joint (fun word _ => if word.toNat = N then 0 else 1) left right).trans ?_
    refine (ExecutionState.referenceFiberSum_congr_on_positive state _ (fun _ _ => 0)
      ?_ left right).trans ?_
    · intro entry positive _
      simp only [admitted entry positive, ite_true, mul_zero, Finset.sum_const_zero]
    · simp only [ExecutionState.referenceFiberSum, zero_mul, Finset.sum_const_zero]

/-- The actual first sixteen records have the old source law and keep the borrowed modulus. -/
lemma initialSampleBatch_sourceLaw {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N) :
    let code := initialSampleBatch base noQuantum N modulus
    let final := code.execute (sourceEnvironment input) Reference state
    (final.toPMF ((code.execute_mass (sourceEnvironment input) Reference state).trans
      normalized)).map (fun entry => entry.1.read (sourceRead base noQuantum N)) =
        sourceDistribution input ∧
      ∀ entry, 0 < (final.block entry).mass →
        (entry.1.read (bankModulus base noQuantum N modulus)).toNat = N :=
  sourceLaw_and_modulus base noQuantum N modulus input (initialSampleBatch base noQuantum N modulus)
    modulus state normalized admitted
    (initialSampleBatch_caller_weighted_reference base noQuantum N modulus input modulus state
      admitted)

/-- The actual later sixteen records have the old source law and keep the borrowed modulus. -/
lemma laterSampleBatch_sourceLaw {Reference : Register} {History : Type} [Fintype History]
    (state : State (Batch.context base noQuantum N) Reference ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (bankModulus base noQuantum N modulus)).toNat = N) :
    let code := laterSampleBatch base noQuantum N modulus
    let final := code.execute (sourceEnvironment input) Reference state
    (final.toPMF ((code.execute_mass (sourceEnvironment input) Reference state).trans
      normalized)).map (fun entry => entry.1.read (sourceRead base noQuantum N)) =
        sourceDistribution input ∧
      ∀ entry, 0 < (final.block entry).mass →
        (entry.1.read (bankModulus base noQuantum N modulus)).toNat = N :=
  sourceLaw_and_modulus base noQuantum N modulus input (laterSampleBatch base noQuantum N modulus)
    (bankModulus base noQuantum N modulus) state normalized admitted
    (laterSampleBatch_caller_weighted_reference base noQuantum N modulus input modulus state
      admitted)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
