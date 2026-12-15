/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Pool.Opening
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.OddTime.Support
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.OddTime.Batch
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.OddTime.Chain
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Initialization
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.MemberLaw
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.RetryLaw
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.Ledger

/-! # Tight projected quantum ledger of the actual chronological stored-modulus RSA run -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime

noncomputable section

variable [configuration : Configuration]

/-- Same independent odd arithmetic and measured feedback for every member in a batch. -/
def membersOddQuantumPool (N : Nat) : ResourcePool Model :=
  membersPerBatch • Member.Trial.roundOddQuantumPool
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)

/-- Actual bank preparation and complete chronological batches have literal independent pools. -/
def positiveQuantumBudget (N count : Nat) : ResourcePool Model :=
  preparationQuantumBudget (arithmeticBits N) + count • membersOddQuantumPool N

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
  (specification : Input N) (environment : Model.Environment) {Reference : Register}

private abbrev QuantumBank (count : Nat) := bankContext base noQuantum N count

private abbrev quantumPool {pre post : RuntimeCtx .quantum}
    (code : Circuit Model pre post) (path : code.Path) : ResourcePool Model :=
  Circuit.projectedPool Circuit.keepQuantumEvent code path

private def SupportedPool {pre post : RuntimeCtx .quantum} {History : Type} [Fintype History]
    (code : Circuit Model pre post) (env : Model.Environment)
    (incoming : State pre Reference (Model.HiddenState × History))
    (limit : ResourcePool Model) : Prop :=
  ∀ result : Store post × (Model.HiddenState × (History × code.Path)),
    0 < ((code.execute env Reference incoming).block result).mass →
      quantumPool code result.2.2.2 ≤ limit

omit configuration in
private lemma SupportedPool.seq {pre mid post : RuntimeCtx .quantum}
    {History : Type} [Fintype History] (env : Model.Environment)
    (first : Circuit Model pre mid) (last : Circuit Model mid post)
    (incoming : State pre Reference (Model.HiddenState × History)) {left right : ResourcePool Model}
    (firstBound : SupportedPool first env incoming left)
    (lastBound : SupportedPool last env (first.execute env Reference incoming) right) :
    SupportedPool (first.seq last) env incoming (left + right) := by
  intro result positive
  obtain ⟨⟨before, beforePositive, firstPath⟩, after, afterPositive, lastPath⟩ :=
    Circuit.seq_path_support env first last incoming result positive
  let selected : (first.seq last).Path := result.2.2.2
  have onFirst : quantumPool first selected.1 ≤ left :=
    firstPath ▸ firstBound before beforePositive
  have onLast : quantumPool last selected.2 ≤ right :=
    lastPath ▸ lastBound after afterPositive
  exact (Circuit.projectedPool_seq Circuit.keepQuantumEvent first last selected).trans_le
    (add_le_add onFirst onLast)

omit configuration in
private lemma SupportedPool.ofBound {pre post : RuntimeCtx .quantum}
    {History : Type} [Fintype History] (env : Model.Environment)
    (code : Circuit Model pre post) (incoming : State pre Reference (Model.HiddenState × History))
    {limit : ResourcePool Model} (fit : ∀ path, quantumPool code path ≤ limit) :
    SupportedPool code env incoming limit :=
  fun result _ => fit result.2.2.2

omit configuration in
private lemma SupportedPool.rebound {pre post : RuntimeCtx .quantum}
    {History : Type} [Fintype History] (env : Model.Environment) (code : Circuit Model pre post)
    (incoming : State pre Reference (Model.HiddenState × History)) {left right : ResourcePool Model}
    (fit : SupportedPool code env incoming left) (same : left = right) :
    SupportedPool code env incoming right :=
  same ▸ fit

omit configuration in
private lemma SupportedPool.forRange {ctx : RuntimeCtx .quantum} {History : Type} [Fintype History]
    (env : Model.Environment)
    (invariant : ∀ {H : Type} [Fintype H], State ctx Reference (Model.HiddenState × H) → Prop)
    (count : Nat) (body : Fin count → Circuit Model ctx ctx) (bound : ResourcePool Model)
    (preserve : ∀ index {H : Type} [Fintype H] initial, invariant (H := H) initial →
      invariant ((body index).execute env Reference initial))
    (step : ∀ index {H : Type} [Fintype H] initial, invariant (H := H) initial →
      SupportedPool (body index) env initial bound)
    (incoming : State ctx Reference (Model.HiddenState × History)) (ready : invariant incoming) :
    SupportedPool (Circuit.forRange count body) env incoming (count • bound) :=
  Circuit.forRange_supported_projectedPool_le env Circuit.keepQuantumEvent (@invariant) count body
    bound
    (@preserve) (@step) incoming ready

omit configuration in
private lemma SupportedPool.four {pre mid post : RuntimeCtx .quantum}
    {History : Type} [Fintype History] (env : Model.Environment)
    (opening : Circuit Model pre mid) (first later : Circuit Model mid mid)
    (selection : Circuit Model mid post)
    (incoming : State pre Reference (Model.HiddenState × History))
    (initialLimit left right limit : ResourcePool Model)
    (openingBound : ∀ path, quantumPool opening path ≤ initialLimit)
    (firstBound : SupportedPool first env (opening.execute env Reference incoming) left)
    (laterBound : SupportedPool later env
      (first.execute env Reference (opening.execute env Reference incoming)) right)
    (selectionBound : ∀ path, quantumPool selection path ≤ 0)
    (addition : initialLimit + (left + (right + 0)) = limit) :
    SupportedPool (opening.seq (first.seq (later.seq selection))) env incoming limit := by
  let opened := opening.execute env Reference incoming
  let initial := first.execute env Reference opened
  let sampled := later.execute env Reference initial
  have last := SupportedPool.ofBound env selection sampled selectionBound
  have final := SupportedPool.seq env later selection initial laterBound last
  have measured := SupportedPool.seq env first (later.seq selection) opened firstBound final
  have start := SupportedPool.ofBound env opening incoming openingBound
  have complete := SupportedPool.seq env opening (first.seq (later.seq selection))
    incoming start measured
  exact SupportedPool.rebound env _ incoming complete addition

include specification in
private lemma members_supported_pool (largeWidth : 5 ≤ arithmeticBits N) (odd : Odd N)
    (count : Nat) (batch : Fin count) {History : Type} [Fintype History]
    (state : State (QuantumBank base noQuantum N count) Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N count) state)
    (ready : ∀ entry, 0 < (state.block entry).mass →
      batchInputDomain base N count modulus batch (callerView base noQuantum N count entry.1)) :
    SupportedPool (members base noQuantum N modulus count batch) environment state
      (membersOddQuantumPool N) := by
  let cells := frameCells base N count
  exact Member.Trial.physical_rounds_odd_quantumPool
    (callerContext base N count) (caller_noQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) largeWidth
    (ClassicalRoutines.FirstAccepted.cellRead cells.generator)
    (ClassicalRoutines.FirstAccepted.cellRead cells.target)
    (frameModulus N count modulus) environment (modulusWord N) (sourceEncoding specification)
    (source_odd N specification odd) (generatorAt base N count batch) (targetAt base N count batch)
    membersPerBatch (packedDestination base N count batch)
    (members_input_after_write base N count batch modulus) state seeded ready

private lemma measured_recovered_pool (largeWidth : 5 ≤ arithmeticBits N) (odd : Odd N)
    (count : Nat) (batch : Fin count) {History : Type} [Fintype History]
    (state : State (QuantumBank base noQuantum N count) Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N count) state)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      batchInputDomain base N count modulus batch (callerView base noQuantum N count entry.1)) :
    SupportedPool (membersAndRecover base noQuantum N modulus specification count batch)
      environment state (membersOddQuantumPool N) := by
  let sample := members base noQuantum N modulus count batch
  let recoverCode := recover base noQuantum N modulus specification count batch
  let sampled := sample.execute environment Reference state
  have first := members_supported_pool base noQuantum N modulus specification environment
    largeWidth odd count batch state seeded admitted
  have last : SupportedPool recoverCode environment sampled 0 :=
    SupportedPool.ofBound environment recoverCode sampled
      (fun path => (recover_quantumPool_zero base noQuantum N modulus specification count
        batch path).le)
  exact SupportedPool.rebound environment _ state
    (SupportedPool.seq environment sample recoverCode state first last) (add_zero _)

private lemma later_batch_pool (largeWidth : 5 ≤ arithmeticBits N) (odd : Odd N)
    (count : Nat) (batch : Fin count) {History : Type} [Fintype History]
    (state : State (QuantumBank base noQuantum N count) Reference (Model.HiddenState × History))
    (ready : BeforeBatch base noQuantum N modulus count state) :
    SupportedPool (nextBatch base noQuantum N modulus specification count batch)
      environment state (membersOddQuantumPool N) := by
  let draw := nextSource base noQuantum N modulus count batch
  let setup := setupBatch base noQuantum N modulus count batch
  let measure := membersAndRecover base noQuantum N modulus specification count batch
  let drawn := draw.execute environment Reference state
  let prepared := setup.execute environment Reference drawn
  have drawSeed := Source.draw_seeded N (liveModulus base noQuantum N count modulus)
      (bankWrite noQuantum N count (parameterRef base N count batch))
      (bankWrite noQuantum N count (sampleRef base N count batch)) environment
      (memberSeed base noQuantum N count) state ready.1
  have drawAdmitted := next_draw_admission base noQuantum N modulus specification count
    environment batch state ready.2
  have setupSeed := setupBatch_seeded base noQuantum N modulus count batch environment
    drawn drawSeed
  have setupAdmitted := setupBatch_supported base noQuantum N count modulus batch specification
    environment Reference drawn (fun entry active => by
      have matched := drawAdmitted entry active
      refine ⟨matched.1, ⟨Source.chosenSample N (storedSample base N count batch)
        (callerView base noQuantum N count entry.1), ?_⟩⟩
      exact (bank_parameter_read base noQuantum N count batch entry.1).symm.trans matched.2)
  have measurePool := measured_recovered_pool base noQuantum N modulus specification environment
    largeWidth odd count batch prepared setupSeed setupAdmitted
  have drawPool : SupportedPool draw environment state 0 :=
    SupportedPool.ofBound environment draw state
      (fun path => (Source.draw_quantumPool_zero N _ _ _ path).le)
  have setupPool : SupportedPool setup environment drawn 0 :=
    SupportedPool.ofBound environment setup drawn
      (fun path => (setupBatch_quantumPool_zero base noQuantum N modulus count batch path).le)
  have allPool := SupportedPool.seq environment draw (setup.seq measure) state drawPool
    (SupportedPool.seq environment setup measure drawn setupPool measurePool)
  exact SupportedPool.rebound environment _ state allPool
    (by simp only [zero_add])

private lemma later_batches_pool (largeWidth : 5 ≤ arithmeticBits N) (odd : Odd N) (later : Nat)
    {History : Type} [Fintype History]
    (incoming : State (QuantumBank base noQuantum N (later + 1)) Reference
      (Model.HiddenState × History))
    (ready : BeforeBatch base noQuantum N modulus (later + 1) incoming) :
    let body := fun index : Fin later =>
      nextBatch base noQuantum N modulus specification (later + 1) index.succ
    SupportedPool (Circuit.forRange later body) environment incoming
      (later • membersOddQuantumPool N) := by
  let count := later + 1
  let body := fun index : Fin later =>
    nextBatch base noQuantum N modulus specification count index.succ
  let invariant {H : Type} [Fintype H] :=
    BeforeBatch base noQuantum N modulus count (Reference := Reference) (History := H)
  have preserve (index : Fin later) {H : Type} [Fintype H]
      (state : State (QuantumBank base noQuantum N count) Reference (Model.HiddenState × H))
      (current : invariant state) : invariant ((body index).execute environment Reference state) :=
    next_batch_ready base noQuantum N modulus specification environment count index.succ
      state current
  have step (index : Fin later) {H : Type} [Fintype H]
      (state : State (QuantumBank base noQuantum N count) Reference (Model.HiddenState × H))
      (valid : invariant state) :
      SupportedPool (body index) environment state (membersOddQuantumPool N) :=
    later_batch_pool base noQuantum N modulus specification environment largeWidth odd count
      index.succ state valid
  exact SupportedPool.forRange environment (@invariant) later body _ (@preserve) (@step)
    incoming ready

omit configuration in
private lemma positive_pool_formula (later : Nat) (opening batch : ResourcePool Model) :
    opening + (batch + (later • batch + 0)) = opening + (later + 1) • batch := by
  rw [add_zero, succ_nsmul, add_comm (later • batch) batch]

private lemma positive_first_pool (largeWidth : 5 ≤ arithmeticBits N) (odd : Odd N) (later : Nat)
    {History : Type} [Fintype History]
    (state : State base Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N) :
    let count := later + 1
    let opening := firstMemberPrefix base noQuantum N modulus later
    let first := membersAndRecover base noQuantum N modulus specification count 0
    let prepared := opening.execute environment Reference state
    SupportedPool first environment prepared (membersOddQuantumPool N) ∧
      BeforeBatch base noQuantum N modulus count
        (first.execute environment Reference prepared) := by
  let count := later + 1
  let opening := firstMemberPrefix base noQuantum N modulus later
  let prepared := opening.execute environment Reference state
  have ready := firstMemberPrefix_ready base noQuantum N modulus specification later
    environment state admitted
  let first := membersAndRecover base noQuantum N modulus specification count 0
  let seed := memberSeed base noQuantum N count
  let property := live base noQuantum N modulus count
  have initial := measured_recovered_pool base noQuantum N modulus specification environment
    largeWidth odd count 0 prepared ready.1 (fun entry active => (ready.2 entry active).1)
  have actual : ReadyAfterPrefix environment prepared seed property first :=
    (members_recover_contract base noQuantum N modulus specification count
      0 environment prepared ready.1 ready.2).1
  exact ⟨initial, RunReady.ofPrefix environment prepared seed property first actual⟩

private lemma positive_pool (largeWidth : 5 ≤ arithmeticBits N) (odd : Odd N) (later : Nat)
    {History : Type} [Fintype History]
    (state : State base Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N) :
    SupportedPool (positiveCode base noQuantum N modulus specification later) environment
      state (positiveQuantumBudget N (later + 1)) := by
  let count := later + 1
  let opening := firstMemberPrefix base noQuantum N modulus later
  let first := membersAndRecover base noQuantum N modulus specification count 0
  let body := fun index : Fin later =>
    nextBatch base noQuantum N modulus specification count index.succ
  let remaining := Circuit.forRange later body
  let choose := select base noQuantum N count
  let prepared := opening.execute environment Reference state
  let firstDone := first.execute environment Reference prepared
  obtain ⟨firstPool, firstReady⟩ :=
    positive_first_pool base noQuantum N modulus specification environment largeWidth odd
      later state admitted
  have remainingPool := later_batches_pool base noQuantum N modulus specification environment
    largeWidth odd later firstDone firstReady
  let openingBudget := preparationQuantumBudget (arithmeticBits N)
  let assembled := opening.seq (first.seq (remaining.seq choose))
  have same : positiveCode base noQuantum N modulus specification later = assembled := rfl
  have bounded : SupportedPool assembled environment state (positiveQuantumBudget N count) :=
    SupportedPool.four environment opening first remaining choose state
      openingBudget (membersOddQuantumPool N) (later • membersOddQuantumPool N)
      (positiveQuantumBudget N count) (opening_quantumPool base noQuantum N modulus later)
      firstPool remainingPool (fun path => (select_quantumPool_zero base noQuantum N count path).le)
      (positive_pool_formula later openingBudget (membersOddQuantumPool N))
  exact same.symm ▸ bounded

/-- The public resource projection is taken on positive paths of the same complete run. -/
lemma positive_supported_odd_pool_le (largeWidth : 5 ≤ arithmeticBits N) (odd : Odd N) (later : Nat)
    (state : ExecutionState (Store base × Model.HiddenState) (base.register.prod Reference))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (path : (positiveRun base noQuantum N modulus specification later).code.Path)
    (supported : (positiveRun base noQuantum N modulus specification later).Supports
      environment Reference state path) :
    quantumPool (positiveRun base noQuantum N modulus specification later).code path ≤
      positiveQuantumBudget N (later + 1) := by
  classical
  let code := positiveCode base noQuantum N modulus specification later
  let remember := fun entry : Store base × Model.HiddenState => (entry.1, (entry.2, entry.1))
  let initial := state.mapClassical remember
  change 0 < (((code.execute environment Reference initial).mapClassical
    (fun row => row.2.2.2)).block path).mass at supported
  obtain ⟨result, samePath, massPositive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ path).mp supported
  have legal : ∀ entry, 0 < (initial.block entry).mass → (entry.1.read modulus).toNat = N := by
    intro entry active
    obtain ⟨original, same, positive⟩ :=
      (ExecutionState.mapClassical_block_mass_pos_iff state remember entry).mp active
    rw [← congrArg Prod.fst same]
    exact admitted original positive
  rw [← samePath]
  exact positive_pool base noQuantum N modulus specification environment largeWidth odd later
    initial legal result massPositive

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
