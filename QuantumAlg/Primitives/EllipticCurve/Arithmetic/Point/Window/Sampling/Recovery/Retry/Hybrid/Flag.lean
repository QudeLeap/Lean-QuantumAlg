/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.BorrowedInput.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Verifier
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Support
import all QuantumAlg.Core.Execution.State.Support
import all QuantumAlg.Core.Execution.Random.Kernel

/-! # What the paid order decision returns on every live store -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling Sampling.Recovery

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  {services : ClassicalOracleModel} (environment : (StoredWordInput.model services).Environment)
  (source : CInputRef base (Input.shape capacity scalarWidth))
  (witness : Input.Witness capacity scalarWidth)
  {R : Register} {History : Type} [Fintype History]
  (state : State base R (services.HiddenState × History))

private lemma small_record_choice
    (before : Store base × services.HiddenState)
    (valid : Input.valid witness (before.1.read source))
    (small : witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth) :
    let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
    let record := SmallOrder.Preparation.smallRecord (model := StoredWordInput.model services)
      rows witness source environment before
    (record.1.1.read (scanFlag base capacity scalarWidth)).toBool = true ∧
      ∃ word, record.1.1.read (scanOutput base capacity scalarWidth) = .optionSome word ∧
        CertifiedScalar witness word.toNat := by
  intro rows record
  obtain ⟨scalar, bounded, fitted, solves, returned, flag, _⟩ :=
    SmallOrder.Preparation.smallRecord_correct (model := StoredWordInput.model services)
      rows witness source environment before valid small
  exact ⟨congrArg CShape.Value.toBool flag, CShape.wordOfNat (scalarWidth + 4) scalar,
    returned, (congrArg (CertifiedScalar witness) fitted).mpr ⟨bounded, solves⟩⟩

private lemma small_choice_on_supported_store
    (legal : ∀ entry, 0 < (state.block entry).mass → Input.valid witness (entry.1.read source))
    (small : witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (claim : Store (scanContext base capacity scalarWidth) → Prop)
    (holds : ∀ original : Store base × services.HiddenState,
      Input.valid witness (original.1.read source) →
        claim (SmallOrder.Preparation.smallRecord (model := StoredWordInput.model services)
          (SmallOrder.Preparation.windowBaseCount scalarWidth)
          witness source environment original).1.1)
    (entry)
    (live : 0 < (((testedOrder base capacity scalarWidth services source).execute environment
      R state).block entry).mass) : claim entry.1 := by
  obtain ⟨original, same, positive⟩ :=
    (SmallOrder.Preparation.Support.code_small_block_mass_pos_iff
      (model := StoredWordInput.model services)
      (SmallOrder.Preparation.windowBaseCount scalarWidth) witness source environment R state
      legal small entry).mp live
  exact (congrArg claim (congrArg Prod.fst same)).mp
    (holds (original.1, original.2.1) (legal original positive))

private lemma small_order_records
    (legal : ∀ entry, 0 < (state.block entry).mass → Input.valid witness (entry.1.read source))
    (small : witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (entry)
    (live : 0 < (((testedOrder base capacity scalarWidth services source).execute environment
      R state).block entry).mass) :
    (entry.1.read (scanFlag base capacity scalarWidth)).toBool = true ∧
      ∃ word, entry.1.read (scanOutput base capacity scalarWidth) = .optionSome word ∧
        CertifiedScalar witness word.toNat := by
  let claim (store : Store (scanContext base capacity scalarWidth)) :=
    (store.read (scanFlag base capacity scalarWidth)).toBool = true ∧
      ∃ word, store.read (scanOutput base capacity scalarWidth) = .optionSome word ∧
        CertifiedScalar witness word.toNat
  exact small_choice_on_supported_store base capacity scalarWidth environment source witness
    state legal small claim (fun before valid =>
      small_record_choice base capacity scalarWidth environment source witness before valid small)
    entry live

private lemma kernel_output_support {A B Sample : Type} [Fintype A] [Fintype B]
    [Fintype Sample] {S : Register} (before : ExecutionState A S)
    (sample : A → PMF Sample) (step : A × Sample → B) (decision : DecidableEq B)
    (claim : B → Prop)
    (correct : ∀ entry, 0 < (before.block entry).mass → ∀ draw, claim (step (entry, draw)))
    (entry : B)
    (live : 0 < ((@ExecutionState.mapClassical _ _ _ _ _ decision
      (kernelChoice before sample) step).block entry).mass) : claim entry := by
  obtain ⟨origin, same, positive⟩ :=
    (@ExecutionState.mapClassical_block_mass_pos_iff _ _ _ _ decision _
      (kernelChoice before sample) step entry).mp live
  exact (congrArg claim same).mp (correct origin.1
    (kernelChoice_source_mass_pos before sample origin.1 origin.2 positive) origin.2)

private lemma large_order_flag
    (legal : ∀ entry, 0 < (state.block entry).mass → Input.valid witness (entry.1.read source))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (entry)
    (live : 0 < (((testedOrder base capacity scalarWidth services source).execute environment
      R state).block entry).mass) :
    (entry.1.read (scanFlag base capacity scalarWidth)).toBool = false := by
  let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
  obtain ⟨step, equation, correct, _⟩ :=
    SmallOrder.Preparation.code_large_sampleRecord (model := StoredWordInput.model services)
      rows witness source environment large
  unfold testedOrder at live
  rw [equation R state legal, sampled_register_mass
    (same := (SmallOrder.Preparation.post_register base capacity scalarWidth rows).symm)] at live
  refine kernel_output_support state (fun _ => BitWord.Random.uniformBits scalarWidth)
    (sampledStoreUpdate step) _
    (fun value => (value.1.read (scanFlag base capacity scalarWidth)).toBool = false)
    ?_ entry live
  intro original positive draw
  obtain ⟨_, _, _, _, _, _, _, _, flag, _⟩ :=
    correct (original.1, original.2.1) draw (legal original positive)
  exact congrArg CShape.Value.toBool flag

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
