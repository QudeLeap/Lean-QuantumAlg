/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.PrefixLaw
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.RetryLaw
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.Selection
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.Kernel.Formula

/-!
# Original RSA retry observations of the actual positive program

The first source, the indexed retries and the final first-present factor
write are taken from the actual circuit. The proof keeps the original
chronology for arbitrary caller state, history and Reference.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical

variable {batchExtra : Nat} [configuration : Configuration batchExtra]
  (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
  (input : Input N)

private abbrev operand_noQuantum :=
  (RetainedCells.context_quantumWires base (operandShapes N)).trans noQuantum

private abbrev selection (count : Nat) :=
  Program.parentSelectionStore (operandContext base N) N count

private lemma selection_observer (count : Nat)
    (weight : Store (callerContext base N count) → ℂ)
    (observer : OriginalObserver base N count weight) :
    OriginalObserver base N count (fun store => weight (selection base N count store)) := by
  intro left right agrees
  let inputs := fun batch : Fin count => FirstAccepted.cellRead (factorRef base N count batch)
  have all :
      (fun batch => left.read (inputs batch)) = (fun batch => right.read (inputs batch)) := by
    funext batch
    apply originalReadsAgree_fresh base N count agrees (factorRef base N count batch)
    change (Recycling.ClassicalFrame.factors N (operandContext base N) count batch).key ∉
        (operandContext base N).keys
    exact Recycling.ClassicalFrame.factor_fresh N (operandContext base N) count batch
  have value : FirstAccepted.Direct.Optional.Allocation.value inputs left =
      FirstAccepted.Direct.Optional.Allocation.value inputs right :=
    congrArg (fun read => (List.ofFn read).foldl FirstAccepted.Direct.Optional.retainValue
      .optionNone) all
  apply observer
  unfold selection Program.parentSelectionStore
  change OriginalReadsAgree base N count
    (left.write _ (FirstAccepted.Direct.Optional.Allocation.value inputs left))
    (right.write _ (FirstAccepted.Direct.Optional.Allocation.value inputs right))
  rw [value]
  exact originalReadsAgree_write base N count agrees _ _

private def positiveSuffixKernel (laterCount : Nat)
    (weight : Store (callerContext base N (laterCount + 1)) → ℂ) :
    Store (callerContext base N (laterCount + 1)) → ℂ :=
  let count := laterCount + 1
  batchKernel base N count 0
    (Circuit.forRangeReferenceKernel laterCount
      (fun index => nextBatchKernel base N input count index.succ)
      (fun store => weight (selection base N count store)))

private lemma nextBatchKernel_original (count : Nat) (batch : Fin count) :
    nextBatchKernel base N input count batch =
      Program.nextBatchParentReferenceKernel (operandContext base N) N count batch := by
  funext weight stored
  unfold nextBatchKernel Source.sourceKernel Program.nextBatchParentReferenceKernel
  apply Finset.sum_congr rfl
  intro choice _
  rw [Program.rsaMeasuredParent_sourceStore_value N (sampleRef base N count batch)
    (parameterRef base N count batch) input stored choice]; rfl

private lemma positiveKernel_original (laterCount : Nat)
    (weight : Store (callerContext base N (laterCount + 1)) → ℂ) (store : Store base) :
    let count := laterCount + 1
    Source.sourceKernel N (parameterRef base N count 0) input (sampleRef base N count 0)
        (positiveSuffixKernel base N input laterCount weight)
        (allocatedStore base N count store) =
      Program.positiveParentReferenceKernel (operandContext base N) N laterCount weight
        (RetainedCells.pushStore base (operandShapes N) store) := by
  dsimp only
  let count := laterCount + 1
  have kernels :
      (fun index : Fin laterCount => nextBatchKernel base N input count index.succ) =
        (fun index => Program.nextBatchParentReferenceKernel (operandContext base N) N count
          index.succ) :=
    funext (fun index => nextBatchKernel_original base N input count index.succ)
  unfold Program.positiveParentReferenceKernel Program.sourceParentReferenceKernel
    Source.sourceKernel
  apply Finset.sum_congr rfl
  intro choice _
  change _ * _ = _ * Program.tailParentReferenceKernel (operandContext base N) N laterCount
    weight (Program.sourceStore N (sampleRef base N count 0) (parameterRef base N count 0)
      (allocatedStore base N count store) choice)
  rw [Program.rsaMeasuredParent_sourceStore_value N (sampleRef base N count 0)
    (parameterRef base N count 0) input (allocatedStore base N count store) choice]
  unfold positiveSuffixKernel Program.tailParentReferenceKernel
    Program.laterBatchesParentReferenceKernel
  rw [kernels]; rfl

private def refWeight {context : RuntimeCtx .quantum} {R : Register} {H : Type} [Fintype H]
    (state : State context R (Model.HiddenState × H)) (weight : Store context → ℂ)
    (left right : R.Index) : ℂ :=
  ExecutionState.referenceFiberSum state (fun entry _ => weight entry.1) left right

omit configuration in
private lemma three_stage_weight {physical : RuntimeCtx .quantum}
    (firstBatch later choose : Circuit Model physical physical)
    (env : Model.Environment) {R : Register} {H : Type} [Fintype H]
    (prepared : State physical R (Model.HiddenState × H))
    (endWeight afterChoice afterLater afterFirst : Store physical → ℂ)
    (left right : R.Index) :
    let firstDone := firstBatch.execute env R prepared
    let laterDone := later.execute env R firstDone
    refWeight firstDone afterLater left right = refWeight prepared afterFirst left right →
      refWeight laterDone afterChoice left right = refWeight firstDone afterLater left right →
      refWeight (choose.execute env R laterDone) endWeight left right =
        refWeight laterDone afterChoice left right →
      refWeight ((firstBatch.seq (later.seq choose)).execute env R prepared)
          endWeight left right =
        refWeight prepared afterFirst left right := by
  intro firstDone laterDone firstLaw laterLaw selectionLaw
  have positive := Circuit.referenceFiberSum_execute_seq firstBatch (later.seq choose) env
    prepared endWeight left right
  have retried := Circuit.referenceFiberSum_execute_seq later choose env firstDone
    endWeight left right
  exact positive.trans (retried.trans (selectionLaw.trans (laterLaw.trans firstLaw)))

private def LaterWeights (laterCount : Nat)
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State (bankContext base noQuantum N (laterCount + 1))
      Reference (Model.HiddenState × History))
    (weight : Store (callerContext base N (laterCount + 1)) → ℂ)
    (left right : Reference.Index) : Prop :=
    let count := laterCount + 1
    let later := Circuit.forRange laterCount (fun index =>
      nextBatch base noQuantum N modulus input count index.succ)
    let view := callerView base noQuantum N count
    let afterChoice := fun store => weight (selection base N count store)
    let afterLater := Circuit.forRangeReferenceKernel laterCount
      (fun index => nextBatchKernel base N input count index.succ) afterChoice
    let done := later.execute environment Reference state
    (refWeight done (afterChoice ∘ view) left right =
      refWeight state (afterLater ∘ view) left right) ∧
      (refWeight ((select base noQuantum N count).execute environment Reference done)
          (weight ∘ view) left right = refWeight done (afterChoice ∘ view) left right)

private lemma later_and_select_weights (laterCount : Nat)
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State (bankContext base noQuantum N (laterCount + 1))
      Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N (laterCount + 1)) state)
    (liveModulusOnSupport : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (liveModulus base noQuantum N (laterCount + 1) modulus)).toNat = N)
    (weight : Store (callerContext base N (laterCount + 1)) → ℂ)
    (observer : OriginalObserver base N (laterCount + 1) weight)
    (left right : Reference.Index) :
    LaterWeights base noQuantum N modulus input laterCount environment state weight
      left right := by
  unfold LaterWeights
  dsimp only
  let count := laterCount + 1
  let chooseIndex (index : Fin laterCount) : Fin count := index.succ
  let later := Circuit.forRange laterCount (fun index =>
    nextBatch base noQuantum N modulus input count (chooseIndex index))
  let done := later.execute environment Reference state
  have laterLaw := later_batches_contract base noQuantum N modulus input count environment
    laterCount chooseIndex state seeded liveModulusOnSupport
  have chooseLaw := Program.rsaMeasuredParent_select_parent_referenceFiberSum
    (environment := environment) (operandContext base N) (operand_noQuantum base noQuantum N)
    N count done weight left right
  exact ⟨laterLaw.2 _ (selection_observer base N count weight observer) left right, chooseLaw⟩

private lemma later_after_ready (laterCount : Nat)
    (environment : Model.Environment) {Reference : Register} {H : Type} [Fintype H]
    (prepared : State (bankContext base noQuantum N (laterCount + 1))
      Reference (Model.HiddenState × H))
    (first : Circuit Model (bankContext base noQuantum N (laterCount + 1))
      (bankContext base noQuantum N (laterCount + 1)))
    (ready : ReadyAfterPrefix environment prepared (memberSeed base noQuantum N (laterCount + 1))
      (bankModulus base noQuantum N modulus (laterCount + 1)) first)
    (weight : Store (callerContext base N (laterCount + 1)) → ℂ)
    (observer : OriginalObserver base N (laterCount + 1) weight)
    (left right : Reference.Index) :
    LaterWeights base noQuantum N modulus input laterCount environment
      (first.execute environment Reference prepared) weight left right := by
  have seeded := ready.1
  have admitted := ready.2
  exact later_and_select_weights base noQuantum N modulus input laterCount environment
    (Reference := Reference) (History := H × first.Path) (first.execute environment Reference
      prepared) seeded admitted weight observer left right

private def fromFirstMember (laterCount : Nat) :
    Circuit Model (bankContext base noQuantum N (laterCount + 1))
      (bankContext base noQuantum N (laterCount + 1)) :=
  let count := laterCount + 1
  let firstBatch := membersAndRecover base noQuantum N modulus input count 0
  let later := Circuit.forRange laterCount (fun index =>
    nextBatch base noQuantum N modulus input count index.succ)
  firstBatch.seq (later.seq (select base noQuantum N count))

private lemma suffix_weight (laterCount : Nat)
    (environment : Model.Environment) {Reference : Register} {H : Type} [Fintype H]
    (prepared : State (bankContext base noQuantum N (laterCount + 1)) Reference
      (Model.HiddenState × H))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N (laterCount + 1)) prepared)
    (admitted : ∀ entry, 0 < (prepared.block entry).mass →
      let count := laterCount + 1
      let stored := callerView base noQuantum N count entry.1
      batchInputDomain base N count modulus 0 stored ∧
        batchAgreement base N input count 0 stored)
    (weight : Store (callerContext base N (laterCount + 1)) → ℂ)
    (observer : OriginalObserver base N (laterCount + 1) weight)
    (left right : Reference.Index) :
    let view := callerView base noQuantum N (laterCount + 1)
    refWeight ((fromFirstMember base noQuantum N modulus input laterCount).execute
        environment Reference prepared) (weight ∘ view) left right =
      refWeight prepared (positiveSuffixKernel base N input laterCount weight ∘ view)
        left right := by
  dsimp only
  let count := laterCount + 1
  let physical := bankContext base noQuantum N count
  let view := callerView base noQuantum N count
  let firstBatch : Circuit Model physical physical :=
    membersAndRecover base noQuantum N modulus input count 0
  let later : Circuit Model physical physical := Circuit.forRange laterCount (fun index =>
    nextBatch base noQuantum N modulus input count index.succ)
  let choose : Circuit Model physical physical := select base noQuantum N count
  have firstLaw := members_recover_contract base noQuantum N modulus input count 0
    environment (Reference := Reference) (History := H) prepared seeded admitted
  have laterLaws := later_after_ready base noQuantum N modulus input laterCount environment
    (Reference := Reference) (H := H) prepared firstBatch firstLaw.1 weight observer left right
  let afterChoice := fun store => weight (selection base N count store)
  let afterLater := Circuit.forRangeReferenceKernel laterCount
    (fun index => nextBatchKernel base N input count index.succ) afterChoice
  change refWeight ((firstBatch.seq (later.seq choose)).execute environment Reference prepared)
    (weight ∘ view) left right = _
  exact three_stage_weight firstBatch later choose environment prepared
    (weight ∘ view) (afterChoice ∘ view) (afterLater ∘ view)
    (positiveSuffixKernel base N input laterCount weight ∘ view) left right
    (firstLaw.2 afterLater trivial left right) laterLaws.1 laterLaws.2

/-- Original chronological semantics for the real circuit, through its actual output write. -/
lemma positive_reference_kernel (laterCount : Nat)
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (weight : Store (callerContext base N (laterCount + 1)) → ℂ)
    (observer : OriginalObserver base N (laterCount + 1) weight) (left right : Reference.Index) :
    let count := laterCount + 1
    ExecutionState.referenceFiberSum
      ((positiveRun base noQuantum N modulus input laterCount).code.execute
        environment Reference state)
      (fun entry _ => weight (callerView base noQuantum N count entry.1)) left right =
      ExecutionState.referenceFiberSum state (fun entry _ =>
        Program.positiveParentReferenceKernel (operandContext base N) N laterCount weight
          (RetainedCells.pushStore base (operandShapes N) entry.1)) left right := by
  dsimp only
  let count := laterCount + 1
  let view := callerView base noQuantum N count
  let initialization := firstMemberPrefix base noQuantum N modulus laterCount
  let continuation := fromFirstMember base noQuantum N modulus input laterCount
  let prepared := initialization.execute environment Reference state
  have prefixed := firstMemberPrefix_ready base noQuantum N modulus input laterCount
    environment state admitted
  have suffix := suffix_weight base noQuantum N modulus input laterCount environment
    (Reference := Reference) (H := History × initialization.Path)
    prepared prefixed.1 prefixed.2 weight observer left right
  let afterChoice := fun store => weight (selection base N count store)
  have selectionObserver := selection_observer base N count weight observer
  let afterLater := Circuit.forRangeReferenceKernel laterCount
    (fun index => nextBatchKernel base N input count index.succ) afterChoice
  have laterObserver : OriginalObserver base N count afterLater :=
    forRange_original_observer base N count laterCount _
      (fun index => nextBatchKernel_observer base N input count index.succ)
      afterChoice selectionObserver
  have suffixObserver := batchKernel_observer base N count 0 afterLater laterObserver
  have paidPrefix := firstMemberPrefix_reference_kernel base noQuantum N modulus input
    laterCount environment state admitted (positiveSuffixKernel base N input laterCount weight)
    suffixObserver left right
  have chronological := Circuit.referenceFiberSum_execute_seq initialization continuation
    environment state (weight ∘ view) left right
  have code : (positiveRun base noQuantum N modulus input laterCount).code =
      initialization.seq continuation := rfl
  rw [code]
  refine chronological.trans (suffix.trans (paidPrefix.trans ?_))
  apply congrArg (fun take => ExecutionState.referenceFiberSum state take left right)
  funext entry _
  exact positiveKernel_original base N input laterCount weight entry.1

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
