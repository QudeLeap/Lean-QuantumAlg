/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Reference
import all QuantumAlg.Core.Execution.Reference.Observation
import all QuantumAlg.Core.Execution.Measurement.Fibers

/-! # The real paid prefix has a product of the actual selected sample factors -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    [BitWord.Selected (.quantum gates oracles operations services)] {ctx : RuntimeCtx .quantum}
    {countWidth slots : Nat} (reads : RetryReads ctx countWidth) (count : Nat)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    {Reference : Register} {sampleShape : CShape} {Outcome : Type}
    (readSample : Fin slots → CInputRef ctx sampleShape)
    (decode : sampleShape.Value → Outcome) (outcomes : Fin slots → Outcome)
    (probability : Outcome → ℂ)
    (round : Fin slots → Circuit (.quantum gates oracles operations services) ctx ctx)
    (ready : ∀ {History : Type} [Fintype History],
      State ctx Reference (services.HiddenState × History) → Prop)

private def sampleFactor (slot : Fin slots) (value : sampleShape.Value) : ℂ :=
  if slot.val < count then if decode value = outcomes slot then 1 else 0 else 1

private def bornFactor (slot : Fin slots) : ℂ :=
  if slot.val < count then probability (outcomes slot) else 1

/-- Multiplying the exact local factor laws along the actual stored loop retains its entire
reference. Inactive slots contribute exactly one and require no sampled value. -/
lemma selectedSampling_product_reference
    (canObserve : ∀ {shape : CShape}, CInputRef ctx shape → Prop)
    (addSample : ∀ {shape : CShape} (observed : CInputRef ctx shape) (slot : Fin slots),
      canObserve observed → canObserve (.product observed (readSample slot)))
    (stepReady : ∀ (slot : Fin slots) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      ready state → ready ((selectedSlot reads slot.val (round slot)).execute
        environment Reference state))
    (slotLaw : ∀ (slot : Fin slots) {shape : CShape} (observed : CInputRef ctx shape),
      canObserve observed → List.Disjoint observed.storageKeys (readSample slot).storageKeys →
      ∀ (weight : shape.Value → ℂ) {History : Type} [Fintype History]
        (state : State ctx Reference (services.HiddenState × History)), ready state →
        ∀ left right : Reference.Index,
          ExecutionState.referenceFiberSum
            ((selectedSlot reads slot.val (round slot)).execute environment Reference state)
            (fun row _ => weight (row.1.read observed) *
              sampleFactor count decode outcomes slot (row.1.read (readSample slot))) left right =
          ExecutionState.referenceFiberSum state
            (fun row _ => weight (row.1.read observed) *
              bornFactor count outcomes probability slot) left right)
    (distinct : ∀ {a b : Fin slots}, a ≠ b →
      List.Disjoint (readSample a).storageKeys (readSample b).storageKeys)
    (length : Nat) (schedule : Fin length → Fin slots) (unique : Function.Injective schedule)
    {shape : CShape} (observed : CInputRef ctx shape) (untouched : canObserve observed)
    (aside : ∀ index, List.Disjoint observed.storageKeys (readSample (schedule index)).storageKeys)
    (weight : shape.Value → ℂ) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) (prior : ready state)
    (left right : Reference.Index) :
    let program := selectedSampling reads length (fun index => (schedule index).val)
      (fun index => round (schedule index))
    ExecutionState.referenceFiberSum (program.execute environment Reference state)
      (fun row _ => weight (row.1.read observed) *
        ∏ index : Fin length, sampleFactor count decode outcomes (schedule index)
          (row.1.read (readSample (schedule index)))) left right =
    ExecutionState.referenceFiberSum state (fun row _ => weight (row.1.read observed) *
      ∏ index : Fin length, bornFactor count outcomes probability (schedule index)) left right := by
  induction length generalizing shape History with
  | zero =>
    simp only [selectedSampling, Circuit.forRange, Circuit.execute_id, Fin.prod_univ_zero, mul_one]
    exact ExecutionState.referenceFiberSum_mapClassical state _ _ _ _
  | succ length ih =>
    let first := schedule 0
    let head := selectedSlot reads first.val (round first)
    let followed := fun index : Fin length => schedule index.succ
    let tail := selectedSampling reads length (fun index => (followed index).val)
      (fun index => round (followed index))
    let middle := head.execute environment Reference state
    let firstRead := readSample first
    let both := CInputRef.product observed firstRead
    let firstFactor := sampleFactor count decode outcomes first
    let attached (value : (CShape.product shape sampleShape).Value) :=
      weight value.first * firstFactor value.second
    have safely (index : Fin length) :
        List.Disjoint both.storageKeys (readSample (followed index)).storageKeys := by
      have apart : first ≠ followed index := fun same =>
        Fin.succ_ne_zero index (unique same.symm)
      apply List.disjoint_left.mpr
      intro key inBoth inTail
      change key ∈ observed.storageKeys ++ firstRead.storageKeys at inBoth
      rcases List.mem_append.mp inBoth with basis | headCell
      · exact List.disjoint_left.mp (aside index.succ) basis inTail
      · exact List.disjoint_left.mp (distinct apart) headCell inTail
    have remaining := ih followed (fun _ _ same => Fin.succ_injective _ (unique same))
      both (addSample observed first untouched) safely attached middle (stepReady first state prior)
    have composed := Circuit.referenceFiberSum_execute_seq head tail environment state
      (fun store => weight (store.read observed) *
        ∏ index : Fin (length + 1), sampleFactor count decode outcomes (schedule index)
          (store.read (readSample (schedule index)))) left right
    refine composed.trans ?_
    simp only [Fin.prod_univ_succ]
    let product := ∏ index : Fin length, bornFactor count outcomes probability (followed index)
    have combined := slotLaw first observed untouched (aside 0)
      (fun value => weight value * product) state prior left right
    have remaining' :
        ExecutionState.referenceFiberSum (tail.execute environment Reference middle)
          (fun row _ => weight (row.1.read observed) *
            (firstFactor (row.1.read firstRead) *
              ∏ index : Fin length, sampleFactor count decode outcomes (followed index)
                (row.1.read (readSample (followed index))))) left right =
        ExecutionState.referenceFiberSum middle
          (fun row _ => (weight (row.1.read observed) *
            firstFactor (row.1.read firstRead)) * product) left right := by
      dsimp only at remaining
      have observedProduct (store : Store ctx) :
          store.read both = .product (store.read observed) (store.read firstRead) := rfl
      refine Eq.trans ?_ (remaining.trans ?_)
      · congr 1
        funext row _
        rw [observedProduct]
        exact (mul_assoc _ _ _).symm
      · rfl
    refine remaining'.trans ?_
    have rearranged :
        ExecutionState.referenceFiberSum middle
          (fun row _ => (weight (row.1.read observed) *
            firstFactor (row.1.read firstRead)) * product) left right =
        ExecutionState.referenceFiberSum middle
          (fun row _ => (weight (row.1.read observed) * product) *
            firstFactor (row.1.read firstRead)) left right := by
      congr 1
      funext row basis
      ac_rfl
    refine rearranged.trans (combined.trans ?_)
    congr 1
    funext row _
    dsimp only [product, first, followed]
    ac_rfl

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
