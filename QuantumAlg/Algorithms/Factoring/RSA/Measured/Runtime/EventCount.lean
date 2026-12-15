/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Resources
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Source.Events
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Resources
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Counts
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Events
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight

/-! # Event cardinality of the complete paid-input measured RSA path -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime

noncomputable section

private def CountBound {pre post : RuntimeCtx .quantum} (code : Circuit Model pre post)
    (bound : Nat) : Prop :=
  ∀ path, (code.eventTrace path).length ≤ bound

private lemma CountBound.seq {pre mid post : RuntimeCtx .quantum}
    (first : Circuit Model pre mid) (next : Circuit Model mid post)
    {a b : Nat} (firstBound : CountBound first a) (nextBound : CountBound next b) :
    CountBound (first.seq next) (a + b) := by
  intro path
  change (first.eventTrace path.1 ++ next.eventTrace path.2).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add (firstBound path.1) (nextBound path.2)

private lemma CountBound.ofPool {pre post : RuntimeCtx .quantum}
    (code : Circuit Model pre post) (pool : ResourcePool Model)
    (bounded : ∀ path, code.resourcePool path ≤ pool) :
    CountBound code pool.card := by
  intro path
  have count := Multiset.card_le_card (bounded path)
  simpa only [Circuit.resourcePool, ResourcePool.ofList, Multiset.coe_card] using count

private lemma resetBudget_card (width : Nat) :
    (BankReset.eventBudget width).card = 2 * (2 * width + 4) := by
  simp only [BankReset.eventBudget, Multiset.card_add, Multiset.card_nsmul,
    ResourcePool.singleton, Multiset.card_replicate, Nat.mul_one, Nat.two_mul]

private lemma seedBudget_card (width : Nat) :
    (Preparation.seedEventBudget width).card = 3 := by
  simp only [Preparation.seedEventBudget, Preparation.seedClassicalTrace, Multiset.card_add,
    ResourcePool.ofList_cons, ResourcePool.ofList_nil, ResourcePool.singleton,
    Multiset.card_replicate, Multiset.card_zero]

private lemma preparationBudget_card (width : Nat) :
    (Preparation.runtimePrepareEventBudget width).card = 2 * width + 7 := by
  simp only [Preparation.runtimePrepareEventBudget, ResourcePool.scale, Multiset.card_add,
    Multiset.card_nsmul, seedBudget_card, ResourcePool.singleton,
    Multiset.card_replicate, Nat.mul_one]

/-- A round emits two measured streams, one paid pack, a physical reset and a paid reload. -/
def roundEventCountBound (N : Nat) : Nat :=
  Member.programEventCountBound (shortLogBits N) (tradeoffBits N) (arithmeticBits N) + 1 +
    (2 * (2 * arithmeticBits N + 4) + 3)

private abbrev setupEvents (N : Nat) := (Trial.setupEnvelope N).card

variable [configuration : Configuration]

private abbrev recoverEvents (N : Nat) :=
  (LatticeFixedBatchRecoveryMachine.runtimeEventEnvelope (model := Model) N
    (arithmeticBits N + 1) configuration.additionalMembers).card

private abbrev sourceEvents (N : Nat) := (Source.drawEnvelope N).card

private abbrev selectEvents (N count : Nat) :=
  (FirstAccepted.Direct.Optional.Allocation.eventEnvelope Model (modulusBits N) count).card

private def batchEvents (N : Nat) : Nat :=
  sourceEvents N + (setupEvents N + (membersPerBatch * roundEventCountBound N + recoverEvents N))

/-- Independent cardinality includes actual restoring instructions and all configured rows. -/
def runEventCountBound (N : Nat) : Nat → Nat
  | 0 => 0
  | later + 1 => 2 * arithmeticBits N + 7 + (later + 1) * batchEvents N +
      selectEvents N (later + 1)

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

private lemma member_count (count : Nat) (batch : Fin count) (index : Fin membersPerBatch) :
    CountBound (member base noQuantum N modulus count batch index) (roundEventCountBound N) := by
  intro path
  let frame := callerContext base N count
  let noWires := caller_noQuantum base noQuantum N count
  let m := shortLogBits N
  let ell := tradeoffBits N
  let w := arithmeticBits N
  let generator := FirstAccepted.cellRead (frameCells base N count).generator
  let target := FirstAccepted.cellRead (frameCells base N count).target
  let input := frameModulus N count modulus
  let output := packedRef base N count batch index
  let code := Member.Trial.round frame noWires m ell w generator target input output
  let selected : code.Path := path
  have trace := congrArg List.length
    (Member.Trial.round_trace frame noWires m ell w generator target input output selected)
  rw [List.length_append, List.length_append, List.length_append] at trace
  refine trace.trans_le ?_
  have actual := Member.program_eventCount_le frame noWires m ell w input generator target
    selected.1.1
  have reset := CountBound.ofPool (BankReset.code frame noWires m ell w) _
    (BankReset.measuredBankReset_events frame noWires m ell w) selected.2.1
  have reload := CountBound.ofPool
    (Preparation.seedProgram w (context_wires frame noWires m ell w)
      (Stream.input frame noWires m ell w input)) _
    (Preparation.seedProgram_pool_le w (context_wires frame noWires m ell w)
      (Stream.input frame noWires m ell w input)) selected.2.2
  rw [List.length_singleton, roundEventCountBound]
  rw [resetBudget_card] at reset
  rw [seedBudget_card] at reload
  exact Nat.add_le_add (Nat.add_le_add_right actual 1) (Nat.add_le_add reset reload)

private lemma members_count (count : Nat) (batch : Fin count) :
    CountBound (members base noQuantum N modulus count batch)
      (membersPerBatch * roundEventCountBound N) :=
  Circuit.forRange_eventCount_le membersPerBatch (member base noQuantum N modulus count batch)
    (roundEventCountBound N) (member_count base noQuantum N modulus count batch)

private lemma recovery_count (input : Input N) (count : Nat) (batch : Fin count) :
    CountBound (recover base noQuantum N modulus input count batch) (recoverEvents N) :=
  CountBound.ofPool _ _ (LatticeFixedBatchRecoveryMachine.runtimeInto_pool_le input _ _ _ _)

private lemma nextBatch_count (input : Input N) (count : Nat) (batch : Fin count) :
    CountBound (nextBatch base noQuantum N modulus input count batch) (batchEvents N) :=
  CountBound.seq _ _ (CountBound.ofPool _ _ (Source.draw_pool_le N _ _ _))
    (CountBound.seq _ _ (CountBound.ofPool _ _ (setupBatch_pool_le base noQuantum N modulus _ _))
      (CountBound.seq _ _ (members_count base noQuantum N modulus count batch)
        (recovery_count base noQuantum N modulus input count batch)))

private lemma allocation_count (count : Nat) :
    CountBound (allocate base N count) 0 := by
  intro path
  rw [allocation_trace]
  exact le_rfl

private lemma prepareBank_count (count : Nat) :
    CountBound (prepareBank base noQuantum N modulus count) (2 * arithmeticBits N + 7) := by
  intro path
  let frame := callerContext base N count
  let noWires := caller_noQuantum base noQuantum N count
  let m := shortLogBits N
  let ell := tradeoffBits N
  let w := arithmeticBits N
  let input := frameModulus N count modulus
  have count := CountBound.ofPool (Preparation.runtimePrepare frame noWires m ell w input) _
    (Preparation.runtimePrepare_pool_le frame noWires m ell w input) path
  exact count.trans_eq (preparationBudget_card w)

private lemma initial_count (later : Nat) :
    CountBound (firstMemberPrefix base noQuantum N modulus later)
      (0 + (sourceEvents N + ((2 * arithmeticBits N + 7) + setupEvents N))) :=
  CountBound.seq _ _ (allocation_count base N _)
    (CountBound.seq _ _ (CountBound.ofPool _ _ (Source.draw_pool_le N _ _ _))
      (CountBound.seq _ _ (prepareBank_count base noQuantum N modulus _)
        (CountBound.ofPool _ _ (setupBatch_pool_le base noQuantum N modulus _ _))))

omit configuration in
private lemma sumBatchEvents (draw prep setup member recover select later : Nat) :
    (0 + (draw + (prep + setup))) +
      (member + recover + (later * (draw + (setup + (member + recover))) + select)) =
      prep + (later + 1) * (draw + (setup + (member + recover))) + select := by
  rw [Nat.succ_mul later, Nat.zero_add]
  ac_rfl

private lemma runEventCount_formula (later : Nat) :
    (0 + (sourceEvents N + ((2 * arithmeticBits N + 7) + setupEvents N))) +
      (membersPerBatch * roundEventCountBound N + recoverEvents N +
        (later * batchEvents N + selectEvents N (later + 1))) =
      runEventCountBound N (later + 1) :=
  sumBatchEvents (sourceEvents N) (2 * arithmeticBits N + 7) (setupEvents N)
    (membersPerBatch * roundEventCountBound N) (recoverEvents N) (selectEvents N (later + 1)) later

omit configuration in
private lemma CountBound.rebound {pre post : RuntimeCtx .quantum} (code : Circuit Model pre post)
    {left right : Nat} (bounded : CountBound code left) (same : left = right) :
    CountBound code right :=
  same ▸ bounded

private lemma positive_count_children (input : Input N) (later : Nat) :
    let count := later + 1
    let body := fun index : Fin later => nextBatch base noQuantum N modulus input count index.succ
    let first := (members base noQuantum N modulus count 0).seq
      (recover base noQuantum N modulus input count 0)
    let ending := (Circuit.forRange later body).seq (select base noQuantum N count)
    CountBound (first.seq ending)
      (membersPerBatch * roundEventCountBound N + recoverEvents N +
        (later * batchEvents N + selectEvents N count)) := by
  dsimp only
  let count := later + 1
  let body := fun index : Fin later => nextBatch base noQuantum N modulus input count index.succ
  have remaining := Circuit.forRange_eventCount_le later body (batchEvents N)
    (fun index => nextBatch_count base noQuantum N modulus input count index.succ)
  have selection : CountBound (select base noQuantum N count) (selectEvents N count) :=
    CountBound.ofPool _ _ (FirstAccepted.Direct.Optional.Allocation.into_pool_le _ _)
  exact CountBound.seq _ _
    (CountBound.seq _ _ (members_count base noQuantum N modulus count 0)
      (recovery_count base noQuantum N modulus input count 0))
    (CountBound.seq _ _ remaining selection)

private lemma positive_count (input : Input N) (later : Nat) :
    CountBound (positiveCode base noQuantum N modulus input later)
      (runEventCountBound N (later + 1)) :=
  CountBound.rebound _ (CountBound.seq _ _ (initial_count base noQuantum N modulus later)
    (positive_count_children base noQuantum N modulus input later)) (runEventCount_formula N later)

/-- Every path of the real positive or zero-count algorithm satisfies the width-only count. -/
lemma run_eventCount_le (input : Input N) (count : Nat)
    (path : (run base noQuantum N modulus input count).code.Path) :
    ((run base noQuantum N modulus input count).code.eventTrace path).length ≤
      runEventCountBound N count := by
  cases count with
  | zero =>
      let selected : (NativeRetryEmpty.code base N).Path := path
      exact (congrArg List.length (NativeRetryEmpty.code_eventTrace base N selected)).le
  | succ later => exact positive_count base noQuantum N modulus input later path

/-- Each native classical operation contributes its declared unit weight to the same ledger. -/
lemma run_classicalOperations_le (input : Input N) (count : Nat)
    (path : (run base noQuantum N modulus input count).code.Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((run base noQuantum N modulus input count).code.resourcePool path) ≤
      runEventCountBound N count := by
  let events := (run base noQuantum N modulus input count).code.resourcePool path
  have bounded := Multiset.sum_map_le_sum_map Resource.Event.classicalOperationWeight
    (fun _ : Resource.Event Model => 1) (s := events)
    (fun event _ => by cases event <;> simp [Resource.Event.classicalOperationWeight])
  have cardBound : ResourcePool.weightedCount Resource.Event.classicalOperationWeight events ≤
      events.card := by
    simpa only [ResourcePool.weightedCount, Multiset.map_const', Multiset.sum_replicate,
      Nat.nsmul_eq_mul, Nat.mul_one] using bounded
  exact cardBound.trans (run_eventCount_le base noQuantum N modulus input count path)

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
