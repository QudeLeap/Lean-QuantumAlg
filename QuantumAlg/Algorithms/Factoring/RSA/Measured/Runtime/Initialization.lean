/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Setup
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Frame.Separation
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Source
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Parameters
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Trial.Operands
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Trial
import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Observation
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Frame
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Execution.Basis.Seeded.Processing
import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation
import all QuantumAlg.Core.Execution.Circuit.Support.Sequence
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Store
import all QuantumAlg.Core.Execution.Classical.Retained.Execution
import all QuantumAlg.Core.Execution.Classical.Retained.Read
import all QuantumAlg.Core.Execution.Reference.Admission
import all QuantumAlg.Core.Execution.State.Support
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation.Observation
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Execution

/-!
# The original first RSA draw feeds the actual reusable bank

Retained allocation keeps the original borrowed input. The first paid
source draw precedes allocation and seeding of the single quantum bank.
The actual setup then reads that same source record and establishes the
input domain of the first member.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU ShortDLP.CompiledMAU.Recycling.Measured
open scoped BigOperators

attribute [local instance] Classical.decEq
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private lemma read_pushPacked (m ell width : Nat) (base : RuntimeCtx .quantum) (count : Nat)
    {shape : CShape} (input : CInputRef base shape) (store : Store base) :
    (Recycling.ClassicalFrame.pushPacked m ell width base count store).read
      (RuntimeResults.liftInput m ell width input count) = store.read input := by
  induction count generalizing base with
  | zero => rfl
  | succ count previous =>
      let key := base.canonicalFreshKey
      let packed := CShape.bits (RuntimeRound.resultBits m ell width)
      let lifted : CInputRef (RuntimeResults.next m ell width base) shape :=
        input.underRetained key packed base.canonicalFreshKey_fresh
      let pushed : Store (RuntimeResults.next m ell width base) :=
        store.pushRetained key packed base.canonicalFreshKey_fresh
      exact (previous _ lifted pushed).trans
        (Store.read_pushRetained_underRetained store key packed base.canonicalFreshKey_fresh input)

variable [configuration : Configuration]

private lemma read_pushBatch (base : RuntimeCtx .quantum) (N : Nat)
    {shape : CShape} (input : CInputRef base shape) (store : Store base) :
    (Recycling.ClassicalFrame.pushBatch base N store).read
      (Recycling.ClassicalFrame.batchInput N input) = store.read input := by
  let sampled := Recycling.ClassicalFrame.sampled base N
  let outcomes := Recycling.ClassicalFrame.outcomes base N
  let source : Store sampled := ShorStyle.Canonical.Sampler.Retained.pushStore N store
  let lifted : CInputRef sampled shape := ShorStyle.Canonical.Sampler.Retained.liftInput input
  let packed : Store outcomes := Recycling.ClassicalFrame.pushPacked
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) sampled membersPerBatch source
  let packedInput : CInputRef outcomes shape := RuntimeResults.liftInput
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) lifted membersPerBatch
  have first := Store.read_pushRetained_underRetained packed outcomes.canonicalFreshKey
    (LatticeBatchRecoveryOutput.OutputShape N) outcomes.canonicalFreshKey_fresh packedInput
  have second := read_pushPacked (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
    sampled membersPerBatch lifted source
  exact first.trans (second.trans
    (ShorStyle.Canonical.Sampler.Retained.pushStore_read_liftInput (N := N) store input))

private lemma read_pushBatches (base : RuntimeCtx .quantum) (N count : Nat)
    {shape : CShape} (input : CInputRef base shape) (store : Store base) :
    (Recycling.ClassicalFrame.pushBatches N base count store).read
      (Recycling.ClassicalFrame.batchesInput N input count) = store.read input := by
  induction count generalizing base with
  | zero => rfl
  | succ count previous =>
      exact (previous (Recycling.ClassicalFrame.batch base N)
        (Recycling.ClassicalFrame.batchInput N input)
        (Recycling.ClassicalFrame.pushBatch base N store)).trans (read_pushBatch base N input store)

private lemma read_pushFrame (base : RuntimeCtx .quantum) (N count : Nat)
    {shape : CShape} (input : CInputRef base shape) (store : Store base) :
    (Recycling.ClassicalFrame.pushStore base N count store).read
      (Recycling.ClassicalFrame.liftInput N count input) = store.read input := by
  let batches := Recycling.ClassicalFrame.batches N base count
  exact (Store.read_pushRetained_underRetained
    (Recycling.ClassicalFrame.pushBatches N base count store) batches.canonicalFreshKey
    (LatticeBatchRecoveryOutput.OutputShape N) batches.canonicalFreshKey_fresh
    (Recycling.ClassicalFrame.batchesInput N input count)).trans
      (read_pushBatches base N count input store)

omit configuration in
private lemma register_transport_block_mass {Label : Type} [Fintype Label]
    {R S Reference : Register} (same : R = S)
    (state : ExecutionState Label (R.prod Reference)) (label : Label) :
    ((Eq.mp (congrArg
        (fun register : Register => ExecutionState Label (register.prod Reference)) same)
        state).block label).mass = (state.block label).mass := by
  cases same
  rfl

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

/-- Real retained allocation transports the borrowed modulus on every supported input block. -/
lemma allocated_modulus_supported (count : Nat) (environment : Model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N) :
    let allocated := (allocate base N count).execute environment Reference state
    ∀ entry, 0 < (allocated.block entry).mass →
      (entry.1.read (frameModulus N count modulus)).toNat = N := by
  let shape := operandShapes N
  let first := RetainedCells.allocate (model := Model) base shape
  let second := Recycling.ClassicalFrame.allocate (operandContext base N) N count
  let middle := first.execute environment Reference state
  let borrowed := (RetainedCells.transport base shape).liftInput modulus
  have firstLaw : ∀ entry, 0 < (middle.block entry).mass →
      (entry.1.read borrowed).toNat = N := by
    intro entry positive
    have actual := RetainedCells.allocate_execute environment base shape state
    change 0 < ((first.execute environment Reference state).block entry).mass at positive
    rw [actual, register_transport_block_mass (RetainedCells.context_register base shape).symm]
      at positive
    obtain ⟨original, same, supported⟩ :=
      (@ExecutionState.mapClassical_block_mass_pos_iff _ _ _ _ (Classical.decEq _) _ state
        _ entry).mp positive
    have preserved : RetainedCells.pushStore base shape original.1 = entry.1 :=
      congrArg Prod.fst same
    rw [← preserved, RetainedCells.pushStore_read_liftInput]
    exact admitted original supported
  let lawful := fun store : Store (callerContext base N count) =>
    (store.read (frameModulus N count modulus)).toNat = N
  have secondLaw : ∀ entry,
      0 < ((second.execute environment Reference middle).block entry).mass → lawful entry.1 := by
    apply ExecutionState.supported_of_reference_zero (second.execute environment Reference middle)
      (fun entry => lawful entry.1)
    intro left right
    have pulled := Recycling.ClassicalFrame.rsaRecyclingFrame_allocate_referenceFiberSum
      (environment := environment) (operandContext base N) N count middle
      (fun store => if lawful store then 0 else 1) left right
    refine pulled.trans ?_
    apply ExecutionState.referenceFiberSum_bad_eq_zero middle
    intro entry positive
    change ((Recycling.ClassicalFrame.pushStore (operandContext base N) N count entry.1).read
      (Recycling.ClassicalFrame.liftInput N count borrowed)).toNat = N
    rw [read_pushFrame]
    exact firstLaw entry positive
  exact Circuit.supported_store_seq environment first second Reference state lawful secondLaw

/-- The original first draw uses the carried modulus and leaves its sampled parameter live. -/
lemma first_source_supported (input : Input N) (laterCount : Nat)
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State (callerContext base N (laterCount + 1)) Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (frameModulus N (laterCount + 1) modulus)).toNat = N) :
    let count := laterCount + 1
    let drawn := (firstSource base N modulus laterCount).execute environment Reference state
    ∀ entry, 0 < (drawn.block entry).mass →
      (entry.1.read (frameModulus N count modulus)).toNat = N ∧
        Source.DrawAgreement N input (FirstAccepted.cellRead (sampleRef base N count 0))
          (FirstAccepted.cellRead (parameterRef base N count 0)) entry.1 := by
  let count := laterCount + 1
  let destination := sampleRef base N count 0
  let output := parameterRef base N count 0
  have separation := frame_source_writable base N count modulus 0
  exact Source.draw_supported_agreement N (frameModulus N count modulus) output input destination
    separation.1 separation.2 environment Reference state admitted

/-- The canonical bank index used by the first member and every later reset. -/
def memberSeed (count : Nat) : (bankContext base noQuantum N count).register.Index :=
  preparedSeed (callerContext base N count) (caller_noQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) (modulusWord N).toNat

private abbrev callerView (count : Nat) := parentStore (callerContext base N count)
  (caller_noQuantum base noQuantum N count) (shortLogBits N) (tradeoffBits N) (arithmeticBits N)

private abbrev sampledParameter (count : Nat) (batch : Fin count) :=
  FirstAccepted.cellRead (parameterRef base N count batch)

private abbrev storedSample (count : Nat) (batch : Fin count) :=
  FirstAccepted.cellRead (sampleRef base N count batch)

private lemma bank_parameter_read (count : Nat) (batch : Fin count)
    (store : Store (bankContext base noQuantum N count)) :
    (callerView base noQuantum N count store).read (sampledParameter base N count batch) =
      store.read (liveParameter base noQuantum N count batch) := by
  let transport := parentTransport (callerContext base N count)
    (caller_noQuantum base noQuantum N count) (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
  let output := parameterRef base N count batch
  exact (parent_input_read base noQuantum N count store
    (sampledParameter base N count batch)).trans
      (congrArg store.read (transport.liftWrite_input output))

private abbrev drawnInputs (input : Input N) (count : Nat) (batch : Fin count)
    (stored : Store (callerContext base N count)) : Prop :=
  (stored.read (frameModulus N count modulus)).toNat = N ∧
    Source.DrawAgreement N input (storedSample base N count batch)
      (sampledParameter base N count batch) stored

omit configuration in
private lemma runtime_prepare_parent_support
    (caller : RuntimeCtx .quantum) (empty : caller.quantumWires = [])
    (m ell width : Nat) (source : CInputRef caller (.unsignedWord (width + 1)))
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State caller Reference (Model.HiddenState × History))
    (property : Store caller → Prop)
    (admitted : ∀ entry, 0 < (state.block entry).mass → property entry.1) :
    let prepared := (ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.runtimePrepare
      caller empty m ell width source).execute environment Reference state
    ∀ entry, 0 < (prepared.block entry).mass →
      property (parentStore caller empty m ell width entry.1) := by
  intro prepared
  let view := parentStore caller empty m ell width
  let weight := fun stored => if property (view stored) then (0 : ℂ) else 1
  apply ExecutionState.supported_of_reference_zero prepared
    (fun entry => property (view entry.1))
  intro left right
  have law :=
    ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.runtimePrepare_reference_store
      caller empty m ell width source environment Reference state weight left right
  have weightRead (stored : Store caller) :
      weight (PreparationObservation.preparedStore caller empty m ell width stored) =
        (if property stored then 0 else 1) :=
    congrArg (fun current : Store caller => if property current then (0 : ℂ) else 1)
      (PreparationObservation.preparedStore_parentStore caller empty m ell width stored)
  refine law.trans ?_
  exact (congrArg (fun observed => ExecutionState.referenceFiberSum state observed left right)
    (funext fun entry => funext fun _ => weightRead entry.1)).trans
      (ExecutionState.referenceFiberSum_bad_eq_zero state
        (fun entry => property entry.1) admitted left right)

/-- The native bank allocator preserves the actual draw and loads the same live modulus. -/
lemma prepareBank_ready (input : Input N) (count : Nat) (batch : Fin count)
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State (callerContext base N count) Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      drawnInputs base N modulus input count batch entry.1) :
    let prepared := (prepareBank base noQuantum N modulus count).execute
      environment Reference state
    BasisSeeded.Holds (memberSeed base noQuantum N count) prepared ∧
      ∀ entry, 0 < (prepared.block entry).mass →
        drawnInputs base N modulus input count batch
          (callerView base noQuantum N count entry.1) := by
  intro prepared
  let ctx := callerContext base N count
  let empty := caller_noQuantum base noQuantum N count
  have value := measuredRSA_modulusWord_toNat N
  have positive : 0 < (modulusWord N).toNat :=
    value.symm ▸ Nat.zero_lt_of_lt input.modulus_gt_one
  have fitted : (modulusWord N).toNat ≤ 2 ^ arithmeticBits N :=
    value.symm ▸ Nat.le_of_lt (modulus_lt_arithmeticCapacity N)
  refine ⟨?_, ?_⟩
  · exact (ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.runtimePrepare_seed
      ctx empty (shortLogBits N) (tradeoffBits N) (arithmeticBits N) (modulusWord N).toNat
      positive fitted (frameModulus N count modulus) environment Reference state
      (fun entry active => (admitted entry active).1.trans value.symm)).2.2
  · exact runtime_prepare_parent_support ctx empty (shortLogBits N) (tradeoffBits N)
      (arithmeticBits N) (frameModulus N count modulus) environment state
      (drawnInputs base N modulus input count batch) admitted

/-- Paid member setup leaves the entire seeded quantum and reference state in the same basis. -/
lemma setupBatch_seeded (count : Nat) (batch : Fin count) (environment : Model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (bankContext base noQuantum N count) Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N count) state) :
    BasisSeeded.Holds (memberSeed base noQuantum N count)
      ((setupBatch base noQuantum N modulus count batch).execute environment Reference state) :=
  by
    let step := Trial.setupStep (bankInput noQuantum N count (frameModulus N count modulus))
      (FirstAccepted.cellRead (bankWrite noQuantum N count (parameterRef base N count batch)))
      (bankCells base noQuantum N count)
    rw [setupBatch, Trial.setup_execute]
    exact BasisSeeded.mapStore (memberSeed base noQuantum N count) state seeded
      (fun store => (step store).1)
      (fun entry => (entry.2.1, (entry.2.2, (step entry.1).2)))

/-- The actual setup leaves the sample and its parameter tied to the same positive record. -/
lemma setupBatch_source_agreement (input : Input N) (count : Nat) (batch : Fin count)
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State (bankContext base noQuantum N count) Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      Source.DrawAgreement N input (storedSample base N count batch)
        (sampledParameter base N count batch) (callerView base noQuantum N count entry.1)) :
    let ready := (setupBatch base noQuantum N modulus count batch).execute
      environment Reference state
    ∀ entry, 0 < (ready.block entry).mass →
      Source.DrawAgreement N input (storedSample base N count batch)
        (sampledParameter base N count batch) (callerView base noQuantum N count entry.1) := by
  classical
  dsimp only
  intro entry positive
  let borrowed := liveModulus base noQuantum N count modulus
  let parameter := liveParameter base noQuantum N count batch
  let cells := bankCells base noQuantum N count
  change 0 < (((Trial.setup borrowed parameter cells).execute environment Reference
    state).block entry).mass at positive
  rw [Trial.setup_execute borrowed parameter cells environment Reference state] at positive
  obtain ⟨original, precise, active⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ _).mp positive
  let after := (Trial.setupStep borrowed parameter cells original.1).1
  have same : after = entry.1 := congrArg Prod.fst precise
  have keep {shape : CShape} (ref : CInputRef (callerContext base N count) shape)
      (free : ∀ which, Trial.operandKey cells which ∉
        (bankInput noQuantum N count ref).storageKeys) :
      (callerView base noQuantum N count after).read ref =
        (callerView base noQuantum N count original.1).read ref := by
    rw [parent_input_read, parent_input_read]
    exact Trial.setup_read_other borrowed parameter cells original.1
      (bankInput noQuantum N count ref) free
  rw [← same]
  unfold Source.DrawAgreement Source.chosenSample
  rw [keep (sampledParameter base N count batch)
    (bank_parameter_avoids_setup base N count noQuantum batch),
    keep (storedSample base N count batch) (bank_sample_avoids_setup base N count noQuantum batch)]
  exact admitted original active

private lemma setup_inputs_from_drawn (input : Input N) (count : Nat) (batch : Fin count)
    (stored : Store (bankContext base noQuantum N count))
    (drawn : drawnInputs base N modulus input count batch
      (callerView base noQuantum N count stored)) :
    (stored.read (liveModulus base noQuantum N count modulus)).toNat = N ∧
      ∃ choice : Fin (2 ^ residueSamplingBits N),
        stored.read (liveParameter base noQuantum N count batch) =
          parameterValue input choice := by
  have borrowed :
      ((callerView base noQuantum N count stored).read (frameModulus N count modulus)).toNat =
        (stored.read (liveModulus base noQuantum N count modulus)).toNat :=
    congrArg CShape.Value.toNat
      (parent_input_read base noQuantum N count stored (frameModulus N count modulus))
  exact ⟨borrowed.symm.trans drawn.1,
    ⟨Source.chosenSample N (storedSample base N count batch)
      (callerView base noQuantum N count stored),
      (bank_parameter_read base noQuantum N count batch stored).symm.trans drawn.2⟩⟩

private lemma first_setup_after_draw (input : Input N) (count : Nat) (batch : Fin count)
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (drawn : State (callerContext base N count) Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (drawn.block entry).mass →
      drawnInputs base N modulus input count batch entry.1) :
    let prepare := prepareBank base noQuantum N modulus count
    let setup := setupBatch base noQuantum N modulus count batch
    let prepared := prepare.execute environment Reference drawn
    let ready := setup.execute environment Reference prepared
    BasisSeeded.Holds (memberSeed base noQuantum N count) ready ∧
      ∀ entry, 0 < (ready.block entry).mass →
        batchInputDomain base N count modulus batch (callerView base noQuantum N count entry.1) ∧
          Source.DrawAgreement N input (storedSample base N count batch)
            (sampledParameter base N count batch) (callerView base noQuantum N count entry.1) := by
  intro prepare setup prepared ready
  have bank := prepareBank_ready base noQuantum N modulus input count batch environment drawn
    admitted
  refine ⟨setupBatch_seeded base noQuantum N modulus count batch environment prepared bank.1, ?_⟩
  have legal := setupBatch_supported base noQuantum N count modulus batch input
    environment Reference prepared (fun entry active =>
      setup_inputs_from_drawn base noQuantum N modulus input count batch entry.1
        (bank.2 entry active))
  have agreement := setupBatch_source_agreement base noQuantum N modulus input count batch
    environment prepared (fun entry active => (bank.2 entry active).2)
  exact fun entry active => ⟨legal entry active, agreement entry active⟩

omit configuration in
private def ReadyAfterPrefix {ctx post : RuntimeCtx .quantum}
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History))
    (seed : post.register.Index) (property : Store post → Prop)
    (code : Circuit Model ctx post) : Prop :=
  let ready := code.execute environment Reference state
  BasisSeeded.Holds seed ready ∧
    ∀ entry, 0 < (ready.block entry).mass → property entry.1

omit configuration in
private lemma prefix_sequence_ready {ctx saved sampled bank post : RuntimeCtx .quantum}
    (retain : Circuit Model ctx saved) (draw : Circuit Model saved sampled)
    (prepare : Circuit Model sampled bank) (setup : Circuit Model bank post)
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History))
    (seed : post.register.Index) (property : Store post → Prop)
    (seeded : BasisSeeded.Holds seed (setup.execute environment Reference
      (prepare.execute environment Reference (draw.execute environment Reference
        (retain.execute environment Reference state)))))
    (supported : ∀ entry, 0 < ((setup.execute environment Reference
      (prepare.execute environment Reference (draw.execute environment Reference
        (retain.execute environment Reference state)))).block entry).mass → property entry.1) :
    ReadyAfterPrefix environment state seed property (retain.seq (draw.seq (prepare.seq setup))) :=
  by
  let retained := retain.execute environment Reference state
  let drawn := draw.execute environment Reference retained
  exact ⟨BasisSeeded.seq retain (draw.seq (prepare.seq setup)) environment seed state
      (BasisSeeded.seq draw (prepare.seq setup) environment seed retained
        (BasisSeeded.seq prepare setup environment seed drawn seeded)),
    Circuit.supported_store_seq environment retain (draw.seq (prepare.seq setup)) Reference
      state property (Circuit.supported_store_seq environment draw (prepare.seq setup)
        Reference retained property (Circuit.supported_store_seq environment prepare setup
          Reference drawn property supported))⟩

/-- The complete actual first prefix starts the first member from its original sampled inputs. -/
lemma firstMemberPrefix_ready (input : Input N) (laterCount : Nat)
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N) :
    let count := laterCount + 1
    ReadyAfterPrefix environment state (memberSeed base noQuantum N count)
      (fun stored =>
        batchInputDomain base N count modulus 0 (callerView base noQuantum N count stored) ∧
          Source.DrawAgreement N input (storedSample base N count 0)
            (sampledParameter base N count 0) (callerView base noQuantum N count stored))
      (firstMemberPrefix base noQuantum N modulus laterCount) :=
  by
    let count := laterCount + 1
    let saved := callerContext base N count
    let bank := bankContext base noQuantum N count
    let retain : Circuit Model base saved := allocate base N count
    let draw : Circuit Model saved saved := firstSource base N modulus laterCount
    let prepare : Circuit Model saved bank := prepareBank base noQuantum N modulus count
    let setup : Circuit Model bank bank := setupBatch base noQuantum N modulus count 0
    let retained := retain.execute environment Reference state
    let drawn := draw.execute environment Reference retained
    let seed := memberSeed base noQuantum N count
    let property := fun store : Store bank => batchInputDomain base N count modulus 0
        (callerView base noQuantum N count store) ∧
      Source.DrawAgreement N input (storedSample base N count 0)
        (sampledParameter base N count 0) (callerView base noQuantum N count store)
    have live := allocated_modulus_supported base N modulus count environment state admitted
    have firstDraw := first_source_supported base N modulus input laterCount environment
      retained live
    have armed := first_setup_after_draw base noQuantum N modulus input count 0 environment
      drawn firstDraw
    have wired : firstMemberPrefix base noQuantum N modulus laterCount =
        retain.seq (draw.seq (prepare.seq setup)) := rfl
    rw [wired]
    exact prefix_sequence_ready retain draw prepare setup environment state seed property
      armed.1 armed.2

/-- The later actual draw carries its original uniform source law on the parent Store. -/
lemma nextSource_parent_kernel (input : Input N) (count : Nat) (batch : Fin count)
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State (bankContext base noQuantum N count) Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (liveModulus base noQuantum N count modulus)).toNat = N)
    (weight : Store (callerContext base N count) → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
        ((nextSource base noQuantum N modulus count batch).execute environment Reference state)
        (fun entry _ => weight (callerView base noQuantum N count entry.1)) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => Source.sourceKernel N (parameterRef base N count batch) input
          (sampleRef base N count batch) weight (callerView base noQuantum N count entry.1))
        left right := by
  let view := callerView base noQuantum N count
  let transport := parentTransport (callerContext base N count) (caller_noQuantum base noQuantum
    N count) (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
  let parameter := parameterRef base N count batch
  let sample := sampleRef base N count batch
  have separated := bank_source_writable base N count noQuantum modulus batch
  have actual := Source.draw_reference_kernel N (liveModulus base noQuantum N count modulus)
    (bankWrite noQuantum N count parameter) input (bankWrite noQuantum N count sample)
    separated.1 environment state admitted (fun store => weight (view store)) left right
  refine actual.trans ?_
  apply congrArg (fun observe => ExecutionState.referenceFiberSum state observe left right)
  funext entry _
  unfold Source.sourceKernel
  apply Finset.sum_congr rfl
  intro choice _
  have writes {shape : CShape} (store : Store (bankContext base noQuantum N count))
      (destination : CWriteRef (callerContext base N count) shape) (value : shape.Value) :
      view (store.write (bankWrite noQuantum N count destination) value) =
        (view store).write destination value :=
    transport.workspaceTransport_restrict_write store destination value
  change _ * weight (view ((entry.1.write (bankWrite noQuantum N count sample)
        (.bits (ShorStyle.Canonical.Sampler.PackedSample.storedBits choice))).write
          (bankWrite noQuantum N count parameter) (parameterValue input choice))) =
    _ * weight (((view entry.1).write sample
        (.bits (ShorStyle.Canonical.Sampler.PackedSample.storedBits choice))).write
          parameter (parameterValue input choice))
  rw [writes, writes]

/-- The later actual draw and setup keep the bank ready for the next member loop. -/
lemma next_source_setup_ready (input : Input N) (count : Nat) (batch : Fin count)
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State (bankContext base noQuantum N count) Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N count) state)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (liveModulus base noQuantum N count modulus)).toNat = N) :
    let prepared := ((nextSource base noQuantum N modulus count batch).seq
      (setupBatch base noQuantum N modulus count batch)).execute environment Reference state
    BasisSeeded.Holds (memberSeed base noQuantum N count) prepared ∧
      ∀ entry, 0 < (prepared.block entry).mass →
        batchInputDomain base N count modulus batch (callerView base noQuantum N count entry.1) :=
  by
    let draw := nextSource base noQuantum N modulus count batch
    let setup := setupBatch base noQuantum N modulus count batch
    let drawn := draw.execute environment Reference state
    have drawnSeed := Source.draw_seeded N (liveModulus base noQuantum N count modulus)
      (bankWrite noQuantum N count (parameterRef base N count batch))
      (bankWrite noQuantum N count (sampleRef base N count batch)) environment
      (memberSeed base noQuantum N count) state seeded
    have ready := setupBatch_seeded base noQuantum N modulus count batch environment
      drawn drawnSeed
    exact ⟨BasisSeeded.seq draw setup environment (memberSeed base noQuantum N count) state ready,
      next_source_setup_supported base noQuantum N count modulus batch input environment
        Reference state admitted⟩

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
