/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Batch.Law

/-!
# Chronological composition of actual RSA retries

The draw, batch and restart operate on the same stored modulus and measured
bank. The indexed circuit composes their original conditional kernels while
preserving the hypotheses needed by the next actual batch.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShorStyle.Canonical.Sampler ShortDLP.CompiledMAU.Recycling.Measured
open scoped BigOperators

variable {batchExtra : Nat} [configuration : Configuration batchExtra]
  (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
  (input : Input N) (count : Nat)

private abbrev caller := callerContext base N count
private abbrev bank := bankContext base noQuantum N count

/-- Original uniform source followed by one original batch kernel. -/
def nextBatchKernel (batch : Fin count) (weight : Store (caller base N count) → ℂ) :
    Store (caller base N count) → ℂ :=
  Source.sourceKernel N (parameterRef base N count batch) input (sampleRef base N count batch)
    (batchKernel base N count batch weight)

private lemma nextBatchKernel_observer (batch : Fin count)
    (weight : Store (caller base N count) → ℂ)
    (observer : OriginalObserver base N count weight) :
    OriginalObserver base N count (nextBatchKernel base N input count batch weight) := by
  intro left right agrees
  unfold nextBatchKernel Source.sourceKernel
  apply Finset.sum_congr rfl
  intro choice _
  let value := CShape.Value.bits (PackedSample.storedBits choice)
  let sampleDestination := sampleRef base N count batch
  have sample : OriginalReadsAgree base N count (left.write sampleDestination value)
      (right.write sampleDestination value) := by
    intro shape ref untouched
    exact originalReadsAgree_write base N count agrees sampleDestination value ref untouched
  let paramRef := parameterRef base N count batch
  let param := parameterValue input choice
  have parameter : OriginalReadsAgree base N count
      ((left.write sampleDestination value).write paramRef param)
      ((right.write sampleDestination value).write paramRef param) := by
    intro shape ref untouched
    exact originalReadsAgree_write base N count sample paramRef param ref untouched
  rw [batchKernel_observer base N count batch weight observer _ _ parameter]

private abbrev live (store : Store (bank base noQuantum N count)) :=
  (store.read (liveModulus base noQuantum N count modulus)).toNat = N

variable (environment : Model.Environment) {Reference : Register}
  {History : Type} [Fintype History]

private lemma next_draw_admission (batch : Fin count)
    (state : State (bank base noQuantum N count) Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      live base noQuantum N modulus count entry.1) :
    let drawn := (nextSource base noQuantum N modulus count batch).execute
      environment Reference state
    ∀ entry, 0 < (drawn.block entry).mass →
      live base noQuantum N modulus count entry.1 ∧
        batchAgreement base N input count batch (callerView base noQuantum N count entry.1) := by
  let borrowed := liveModulus base noQuantum N count modulus
  let parameter := bankWrite noQuantum N count (parameterRef base N count batch)
  let sample := bankWrite noQuantum N count (sampleRef base N count batch)
  let parentRead := storedSample base N count batch
  let transport := parentTransport (callerContext base N count)
    (caller_noQuantum base noQuantum N count) (shortLogBits N) (tradeoffBits N)
    (arithmeticBits N)
  have separate := bank_source_writable base N count noQuantum modulus batch
  have drawAgreement := Source.draw_supported_agreement N borrowed parameter input sample
    separate.1 separate.2 environment Reference state admitted
  dsimp only
  intro entry positive
  have actual := drawAgreement entry positive
  have keepSample : (callerView base noQuantum N count entry.1).read parentRead =
      entry.1.read (FirstAccepted.cellRead sample) :=
    (parent_input_read base noQuantum N count entry.1 parentRead).trans
      (congrArg entry.1.read (transport.liftWrite_input (sampleRef base N count batch)))
  have keepParameter := bank_parameter_read base noQuantum N count batch entry.1
  refine ⟨actual.1, ?_⟩
  change ((callerView base noQuantum N count entry.1).read
      (sampledParameter base N count batch)) =
    parameterValue input
      (Source.chosenSample N parentRead (callerView base noQuantum N count entry.1))
  unfold Source.chosenSample
  rw [keepSample, keepParameter]
  exact actual.2

/-- A subsequent actual batch preserves the original bank and exact source-weighted law. -/
lemma nextBatch_contract (batch : Fin count)
    (state : State (bank base noQuantum N count) Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N count) state)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      live base noQuantum N modulus count entry.1) :
    ReadyAfterPrefix environment state (memberSeed base noQuantum N count)
        (live base noQuantum N modulus count)
        (nextBatch base noQuantum N modulus input count batch) ∧
      BatchEffect (callerView base noQuantum N count) (OriginalObserver base N count)
        (nextBatchKernel base N input count batch) environment state
        (nextBatch base noQuantum N modulus input count batch) := by
  let draw := nextSource base noQuantum N modulus count batch
  let body := batchBody base noQuantum N modulus input count batch
  let drawn := draw.execute environment Reference state
  let borrowed := liveModulus base noQuantum N count modulus
  let seed := memberSeed base noQuantum N count
  let view := callerView base noQuantum N count
  let sampledKernel := Source.sourceKernel N (parameterRef base N count batch) input
    (sampleRef base N count batch)
  have drawSeed := Source.draw_seeded N borrowed
    (bankWrite noQuantum N count (parameterRef base N count batch))
    (bankWrite noQuantum N count (sampleRef base N count batch)) environment seed state seeded
  have completed := batchBody_contract base noQuantum N modulus input count batch environment
    drawn drawSeed (next_draw_admission base noQuantum N modulus input count environment batch
      state admitted)
  have literal : nextBatch base noQuantum N modulus input count batch = draw.seq body := rfl
  rw [literal]
  refine ⟨batch_ready_seq draw body environment state seed
    (live base noQuantum N modulus count) completed.1, ?_⟩
  refine batch_effect_seq draw body view (OriginalObserver base N count)
    (batchKernel base N count batch) sampledKernel environment state completed.2 ?_
  intro weight _ left right
  exact nextSource_parent_kernel base noQuantum N modulus input count batch environment state
    admitted weight left right

omit configuration in
private lemma retry_range_contract {physical parent : RuntimeCtx .quantum}
    (env : Model.Environment) (seed : physical.register.Index) (property : Store physical → Prop)
    (view : Store physical → Store parent) (accepts : (Store parent → ℂ) → Prop)
    {R : Register} (steps : Nat) (body : Fin steps → Circuit Model physical physical)
    (kernels : Fin steps → (Store parent → ℂ) → Store parent → ℂ)
    (closed : ∀ index weight, accepts weight → accepts (kernels index weight))
    (each : ∀ index {H : Type} [Fintype H]
      (state : State physical R (Model.HiddenState × H)),
      BasisSeeded.Holds seed state →
      (∀ entry, 0 < (state.block entry).mass → property entry.1) →
      ReadyAfterPrefix env state seed property (body index) ∧
        BatchEffect view accepts (kernels index) env state (body index))
    {H : Type} [Fintype H] (state : State physical R (Model.HiddenState × H))
    (seeded : BasisSeeded.Holds seed state)
    (supported : ∀ entry, 0 < (state.block entry).mass → property entry.1) :
    ReadyAfterPrefix env state seed property (Circuit.forRange steps body) ∧
      BatchEffect view accepts (Circuit.forRangeReferenceKernel steps kernels) env state
        (Circuit.forRange steps body) := by
  have preserves : ∀ n (back : Fin n → (Store parent → ℂ) → Store parent → ℂ),
      (∀ i weight, accepts weight → accepts (back i weight)) →
      ∀ weight, accepts weight → accepts (Circuit.forRangeReferenceKernel n back weight) := by
    intro n
    induction n with
    | zero => intro back ok weight legal; exact legal
    | succ n previous =>
        intro back ok weight legal
        exact ok 0 _ (previous (fun index => back index.succ) (fun i => ok i.succ) weight legal)
  induction steps generalizing H with
  | zero =>
      let tag := fun record : Model.HiddenState × H => (record.1, (record.2, ()))
      have actual := Circuit.execute_id_mapClassical (model := Model) (allowAllocation := true)
        env R state
      have tagged : (Circuit.id (model := Model) (allowAllocation := true) physical).execute
          env R state = state.mapHistory tag :=
        actual.trans (ExecutionState.executionState_mapClassical_congr _ rfl)
      constructor
      · unfold ReadyAfterPrefix
        dsimp only [Circuit.forRange]
        rw [tagged]
        exact ⟨BasisSeeded.mapHistory seed state seeded tag,
          State.supported_store_mapHistory state tag property supported⟩
      · intro weight _ left right
        rw [Circuit.forRange, tagged]
        exact ExecutionState.referenceFiberSum_mapClassical state
          (fun entry => (entry.1, tag entry.2)) (fun entry _ => weight (view entry.1)) left right
  | succ steps previous =>
      let first := body 0
      let later := Circuit.forRange steps (fun index => body index.succ)
      let middle := first.execute env R state
      let back := fun i : Fin steps => kernels i.succ
      have visited := each 0 state seeded supported
      have final := previous (fun i => body i.succ) back (fun i => closed i.succ)
        (fun i => each i.succ) middle visited.1.1 visited.1.2
      constructor
      · exact batch_ready_seq first later env state seed property final.1
      · refine batch_effect_seq first later view accepts
          (Circuit.forRangeReferenceKernel steps back) (kernels 0) env state final.2 ?_
        intro weight legal left right
        obtain ⟨original, admitted, rfl⟩ := legal
        have request := preserves steps back (fun i => closed i.succ) original admitted
        exact visited.2 _ request left right

/-- The actual remaining retry programs compose their original indexed source laws. -/
lemma later_batches_contract (steps : Nat) (chosen : Fin steps → Fin count)
    (state : State (bank base noQuantum N count) Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N count) state)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      live base noQuantum N modulus count entry.1) :
    let body := fun index => nextBatch base noQuantum N modulus input count (chosen index)
    let kernels := fun index => nextBatchKernel base N input count (chosen index)
    ReadyAfterPrefix environment state (memberSeed base noQuantum N count)
        (live base noQuantum N modulus count) (Circuit.forRange steps body) ∧
      BatchEffect (callerView base noQuantum N count) (OriginalObserver base N count)
        (Circuit.forRangeReferenceKernel steps kernels) environment state
        (Circuit.forRange steps body) := by
  dsimp only
  refine retry_range_contract environment (memberSeed base noQuantum N count)
    (live base noQuantum N modulus count) (callerView base noQuantum N count)
    (OriginalObserver base N count) steps
    (fun index => nextBatch base noQuantum N modulus input count (chosen index))
    (fun index => nextBatchKernel base N input count (chosen index))
    (fun index => nextBatchKernel_observer base N input count (chosen index)) ?_
    state seeded admitted
  intro index H finite another valid allowed
  exact nextBatch_contract base noQuantum N modulus input count environment (chosen index)
    another valid allowed

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
