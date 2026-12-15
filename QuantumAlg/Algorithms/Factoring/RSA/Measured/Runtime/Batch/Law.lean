/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Frame.Observers
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.MemberLaw
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.RecoveryLaw
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.PrefixLaw
import all QuantumAlg.Core.Execution.Circuit.Support.Sequence
import all QuantumAlg.Core.Execution.Reference.Kernel

/-!
# The original RSA batch kernel of the stored-modulus program

The actual setup, all configured members and the paid recovery form one
batch. The seed and borrowed modulus are re-established for the next
batch. The original observation factors through the actual four-cell
setup frame and the original indexed terminal and factor destinations.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open scoped BigOperators

attribute [local instance] Classical.decEq

variable [configuration : Configuration]
  (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
  (input : Input N) (count : Nat) (batch : Fin count)

private abbrev caller := callerContext base N count
private abbrev bank := bankContext base noQuantum N count

private lemma sourceMember_observer (row : Fin membersPerBatch)
    (weight : Store (caller base N count) → ℂ)
    (observer : OriginalObserver base N count weight) :
    OriginalObserver base N count (sourceMemberKernel base N count batch row weight) := by
  intro left right agrees
  have parameter := originalReadsAgree_fresh base N count agrees
    (parameterRef base N count batch)
    (Recycling.ClassicalFrame.parameter_fresh N (operandContext base N) count batch)
  unfold sourceMemberKernel
  rw [parameter]
  apply Finset.sum_congr rfl
  intro terminal _
  rw [observer _ _ (originalReadsAgree_write base N count agrees
    (packedDestination base N count batch row) (.bits terminal))]

private lemma recovery_original_reads {left right : Store (caller base N count)}
    (agrees : OriginalReadsAgree base N count left right) :
    OriginalReadsAgree base N count (recoveryKernelStore base N count batch left)
      (recoveryKernelStore base N count batch right) := by
  have sampleRead := originalReadsAgree_fresh base N count agrees
    (sampleRef base N count batch)
    (Recycling.ClassicalFrame.sample_fresh N (operandContext base N) count batch)
  let read := storedSample base N count batch
  have sample : Source.chosenSample N read left = Source.chosenSample N read right := by
    unfold Source.chosenSample
    rw [sampleRead]
  have value : LatticeFixedBatchRecoveryMachine.batchValue (Source.chosenSample N read left)
      (parentTerminals base N count batch) left =
      LatticeFixedBatchRecoveryMachine.batchValue (Source.chosenSample N read right)
        (parentTerminals base N count batch) right := by
    rw [sample]
    unfold LatticeFixedBatchRecoveryMachine.batchValue
    congr 2
    apply List.Vector.ext
    intro row
    simp only [LatticePairRecoveryBatch.preparedSamples, List.Vector.get_map, List.Vector.get_ofFn]
    congr 1
    funext bit
    have terminal := originalReadsAgree_fresh base N count agrees
      (packedRef base N count batch row)
      (Recycling.ClassicalFrame.rsaRecyclingFrame_packedRef_fresh (operandContext base N) N count
        batch row)
    unfold BatchMachine.sourceBits
    exact congrArg (fun packed : CShape.Value (.bits (measurementBits N)) =>
      (packed.bitGet bit).toBool) terminal
  dsimp only [recoveryKernelStore]
  dsimp only [read] at value
  rw [value]
  intro shape first unchanged
  exact originalReadsAgree_write base N count agrees (recoveredFactor base N count batch)
    (LatticeFixedBatchRecoveryMachine.batchValue
      (Source.chosenSample N (storedSample base N count batch) right)
      (parentTerminals base N count batch) right) first unchanged

private lemma forRange_original_observer (steps : Nat)
    (kernels : Fin steps → (Store (caller base N count) → ℂ) →
      Store (caller base N count) → ℂ)
    (closed : ∀ step weight, OriginalObserver base N count weight →
      OriginalObserver base N count (kernels step weight))
    (weight : Store (caller base N count) → ℂ) (observer : OriginalObserver base N count weight) :
    OriginalObserver base N count (Circuit.forRangeReferenceKernel steps kernels weight) := by
  induction steps with
  | zero => exact observer
  | succ steps previous =>
      exact closed 0 _ (previous (fun step => kernels step.succ) (fun step => closed step.succ))

/-- Exactly the original member and recovery kernels on the complete caller Store. -/
def batchKernel (weight : Store (caller base N count) → ℂ) :
    Store (caller base N count) → ℂ :=
  Circuit.forRangeReferenceKernel membersPerBatch (sourceMemberKernel base N count batch)
    (fun store => weight (recoveryKernelStore base N count batch store))

/-- Every original batch observation ignores the four paid setup destinations. -/
lemma batchKernel_observer (weight : Store (caller base N count) → ℂ)
    (observer : OriginalObserver base N count weight) :
    OriginalObserver base N count (batchKernel base N count batch weight) := by
  apply forRange_original_observer base N count membersPerBatch
    (sourceMemberKernel base N count batch)
  · exact sourceMember_observer base N count batch
  · intro left right agrees
    exact observer _ _ (recovery_original_reads base N count batch agrees)

private abbrev batchAgreement (store : Store (caller base N count)) :=
  Source.DrawAgreement N input (storedSample base N count batch)
    (sampledParameter base N count batch) store

variable (environment : Model.Environment) {Reference : Register}
  {History : Type} [Fintype History]

private lemma memberRows_modulus
    (incoming : State (bank base noQuantum N count) Reference (Model.HiddenState × History))
    (law : ∀ entry, 0 < (incoming.block entry).mass →
      batchInputDomain base N count modulus batch (callerView base noQuantum N count entry.1)) :
    ∀ entry, 0 < (incoming.block entry).mass →
      (entry.1.read (liveModulus base noQuantum N count modulus)).toNat = N := by
  intro entry active
  have readback := (law entry active).1
  have carried := congrArg CShape.Value.toNat
    (parent_input_read base noQuantum N count entry.1 (frameModulus N count modulus))
  exact carried.symm.trans (readback.trans (measuredRSA_modulusWord_toNat N))

private def BatchEffect {physical parent : RuntimeCtx .quantum}
    (view : Store physical → Store parent)
    (accepts : (Store parent → ℂ) → Prop)
    (kernel : (Store parent → ℂ) → Store parent → ℂ)
    (env : Model.Environment) {R : Register} {H : Type} [Fintype H]
    (incoming : State physical R (Model.HiddenState × H))
    (code : Circuit Model physical physical) : Prop :=
  let outgoing := code.execute env R incoming
  ∀ (weight : Store parent → ℂ), accepts weight → ∀ left right : R.Index,
    ExecutionState.referenceFiberSum outgoing (fun entry _ => weight (view entry.1)) left right =
      ExecutionState.referenceFiberSum incoming
        (fun entry _ => kernel weight (view entry.1)) left right

omit configuration in
private lemma batch_ready_seq {physical : RuntimeCtx .quantum}
    (first second : Circuit Model physical physical)
    (env : Model.Environment) {R : Register} {H : Type} [Fintype H]
    (incoming : State physical R (Model.HiddenState × H))
    (seed : physical.register.Index) (property : Store physical → Prop)
    (tail : ReadyAfterPrefix env (first.execute env R incoming) seed property second) :
    ReadyAfterPrefix env incoming seed property (first.seq second) :=
  ⟨BasisSeeded.seq first second env seed incoming tail.1,
    Circuit.supported_store_seq env first second R incoming property tail.2⟩

omit configuration in
private lemma batch_effect_seq {physical parent : RuntimeCtx .quantum}
    (first second : Circuit Model physical physical) (view : Store physical → Store parent)
    (accepts : (Store parent → ℂ) → Prop)
    (kernel firstKernel : (Store parent → ℂ) → Store parent → ℂ)
    (env : Model.Environment) {R : Register} {H : Type} [Fintype H]
    (incoming : State physical R (Model.HiddenState × H))
    (tail : BatchEffect view accepts kernel env (first.execute env R incoming) second)
    (head : BatchEffect view
      (fun weight => ∃ requested, accepts requested ∧ kernel requested = weight)
      firstKernel env incoming first) :
    BatchEffect view accepts (fun weight => firstKernel (kernel weight)) env incoming
      (first.seq second) := by
  intro weight legal left right
  have exactSequence := Circuit.referenceFiberSum_execute_seq first second env incoming
    (fun stored => weight (view stored)) left right
  exact exactSequence.trans
    ((tail weight legal left right).trans (head (kernel weight) ⟨weight, legal, rfl⟩ left right))

private abbrev bankModulus (store : Store (bank base noQuantum N count)) : Prop :=
  (store.read (liveModulus base noQuantum N count modulus)).toNat = N

private def membersAndRecover : Circuit Model (bank base noQuantum N count)
    (bank base noQuantum N count) :=
  (members base noQuantum N modulus count batch).seq
    (recover base noQuantum N modulus input count batch)

private lemma members_recover_ready
    (state : State (bank base noQuantum N count) Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N count) state)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      batchInputDomain base N count modulus batch (callerView base noQuantum N count entry.1)) :
    ReadyAfterPrefix environment state (memberSeed base noQuantum N count)
      (bankModulus base noQuantum N modulus count)
      (membersAndRecover base noQuantum N modulus input count batch) := by
  let physical := bank base noQuantum N count
  let measure : Circuit Model physical physical := members base noQuantum N modulus count batch
  let recovery : Circuit Model physical physical :=
    recover base noQuantum N modulus input count batch
  let measured := measure.execute environment Reference state
  let seed := memberSeed base noQuantum N count
  let property := bankModulus base noQuantum N modulus count
  have rows := actual_members_ready base N input count batch noQuantum modulus environment
    state seeded admitted
  have modAfter := memberRows_modulus base noQuantum N modulus count batch measured rows.2
  have restored : ReadyAfterPrefix environment measured seed property recovery :=
    recover_ready base noQuantum N modulus input count batch environment measured rows.1 modAfter
  have literal : membersAndRecover base noQuantum N modulus input count batch =
      measure.seq recovery := rfl
  rw [literal]
  exact batch_ready_seq measure recovery environment state seed property restored

private lemma members_recover_effect
    (state : State (bank base noQuantum N count) Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N count) state)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      batchInputDomain base N count modulus batch (callerView base noQuantum N count entry.1))
    (source : ∀ entry, 0 < (state.block entry).mass →
      batchAgreement base N input count batch (callerView base noQuantum N count entry.1)) :
    BatchEffect (callerView base noQuantum N count) (fun _ => True)
      (batchKernel base N count batch) environment state
      (membersAndRecover base noQuantum N modulus input count batch) := by
  let measure := members base noQuantum N modulus count batch
  let recovery := recover base noQuantum N modulus input count batch
  let measured := measure.execute environment Reference state
  let view := callerView base noQuantum N count
  let recoveredWeight (weight : Store (caller base N count) → ℂ) :=
    fun store => weight (recoveryKernelStore base N count batch store)
  have rows := actual_members_ready base N input count batch noQuantum modulus environment
    state seeded admitted
  have agrees := actual_members_source_agreement base N input count batch noQuantum modulus
    environment state seeded admitted source
  have modAfter := memberRows_modulus base noQuantum N modulus count batch measured rows.2
  refine batch_effect_seq measure recovery view (fun _ => True) recoveredWeight
    (Circuit.forRangeReferenceKernel membersPerBatch (sourceMemberKernel base N count batch))
    environment state ?_ ?_
  · intro weight _ left right
    exact recover_parent_kernel base noQuantum N modulus input count batch environment measured
      (fun entry active => ⟨modAfter entry active, agrees entry active⟩) weight left right
  · intro weight _ left right
    exact actual_members_reference_kernel base N input count batch noQuantum modulus
      environment state seeded admitted weight left right

/-- The real measured rows and paid recovery preserve readiness and the full source kernel. -/
lemma members_recover_contract
    (state : State (bank base noQuantum N count) Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N count) state)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      batchInputDomain base N count modulus batch (callerView base noQuantum N count entry.1) ∧
        batchAgreement base N input count batch (callerView base noQuantum N count entry.1)) :
    ReadyAfterPrefix environment state (memberSeed base noQuantum N count)
        (bankModulus base noQuantum N modulus count)
        (membersAndRecover base noQuantum N modulus input count batch) ∧
      BatchEffect (callerView base noQuantum N count) (fun _ => True)
        (batchKernel base N count batch) environment state
        (membersAndRecover base noQuantum N modulus input count batch) :=
  ⟨members_recover_ready base noQuantum N modulus input count batch environment state seeded
    (fun entry active => (admitted entry active).1),
    members_recover_effect base noQuantum N modulus input count batch environment state seeded
      (fun entry active => (admitted entry active).1)
      (fun entry active => (admitted entry active).2)⟩

/-- The paid batch support and reference law on the same actual setup, members and recovery. -/
lemma batchBody_contract
    (state : State (bank base noQuantum N count) Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N count) state)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      bankModulus base noQuantum N modulus count entry.1 ∧
        batchAgreement base N input count batch (callerView base noQuantum N count entry.1)) :
    ReadyAfterPrefix environment state (memberSeed base noQuantum N count)
        (bankModulus base noQuantum N modulus count)
        (batchBody base noQuantum N modulus input count batch) ∧
      BatchEffect (callerView base noQuantum N count) (OriginalObserver base N count)
        (batchKernel base N count batch) environment state
        (batchBody base noQuantum N modulus input count batch) := by
  let setup := setupBatch base noQuantum N modulus count batch
  let tail := membersAndRecover base noQuantum N modulus input count batch
  let prepared := setup.execute environment Reference state
  have law := setupBatch_supported base noQuantum N count modulus batch input environment
    Reference state (fun entry active => by
      have matching := (admitted entry active).2
      refine ⟨(admitted entry active).1, ⟨Source.chosenSample N (storedSample base N count batch)
        (callerView base noQuantum N count entry.1), ?_⟩⟩
      exact (bank_parameter_read base noQuantum N count batch entry.1).symm.trans matching)
  have agreement := setupBatch_source_agreement base noQuantum N modulus input count batch
    environment state (fun entry active => (admitted entry active).2)
  have preparedSeed := setupBatch_seeded base noQuantum N modulus count batch environment
    state seeded
  have completed := members_recover_contract base noQuantum N modulus input count batch
    environment prepared preparedSeed
    (fun entry active => ⟨law entry active, agreement entry active⟩)
  have literal : batchBody base noQuantum N modulus input count batch =
      setup.seq tail := rfl
  rw [literal]
  refine ⟨batch_ready_seq setup tail environment state (memberSeed base noQuantum N count)
    (bankModulus base noQuantum N modulus count) completed.1, ?_⟩
  refine batch_effect_seq setup tail (callerView base noQuantum N count)
    (OriginalObserver base N count) (batchKernel base N count batch) id environment state ?_ ?_
  · intro weight _ left right
    exact completed.2 weight trivial left right
  · intro weight legal left right
    obtain ⟨requested, observes, rfl⟩ := legal
    exact setupBatch_referenceFiberSum base noQuantum N modulus count batch environment state
      (batchKernel base N count batch requested)
      (batchKernel_observer base N count batch requested observes) left right

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
