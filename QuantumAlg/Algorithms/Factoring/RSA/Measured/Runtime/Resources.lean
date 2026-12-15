/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Frame.Resources
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Source.Resources
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Trial.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Depth
import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Optional.Resources
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Path
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Time
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.Resources
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Resources

/-! # Same-path accounting for every original RSA member and batch -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured
open scoped BigOperators

noncomputable section

variable [configuration : Configuration]

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

private abbrev batchSuffix (_input : Input N) (laterCount : Nat) (index : Fin laterCount) :=
  nextBatchCode base noQuantum N modulus (laterCount + 1) index.succ

lemma setupBatch_unitDepth_le (count : Nat) (batch : Fin count)
    (path : (setupBatch base noQuantum N modulus count batch).Path) :
    (setupBatch base noQuantum N modulus count batch).depth (fun _ => 1) path ≤
      8 + 6 * (arithmeticBits N + 1) :=
  Trial.setup_unitDepth_le _ _ _ path

lemma setupBatch_pool_le (count : Nat) (batch : Fin count)
    (path : (setupBatch base noQuantum N modulus count batch).Path) :
    (setupBatch base noQuantum N modulus count batch).resourcePool path ≤ Trial.setupEnvelope N :=
  Trial.setup_pool_le _ _ _ path

lemma recover_unitDepth_le (input : Input N) (count : Nat) (batch : Fin count)
    (path : (recover base noQuantum N modulus input count batch).Path) :
    (recover base noQuantum N modulus input count batch).depth (fun _ => 1) path ≤
      LatticeFixedBatchRecoveryMachine.runtimeDepthBound N configuration.additionalMembers :=
  LatticeFixedBatchRecoveryMachine.runtimeInto_unitDepth_le input _ _ _ _ path

/-- Each of the original member rows contributes its actual execution depth. -/
lemma members_depth (count : Nat) (batch : Fin count)
    (duration : Resource.Event Model → Nat)
    (path : (members base noQuantum N modulus count batch).Path) :
    (members base noQuantum N modulus count batch).depth duration path =
      ∑ index,
        let worker := member base noQuantum N modulus count batch
        (worker index).depth duration (Circuit.forRangeComponentPath membersPerBatch worker
          path index) :=
  Circuit.forRange_depth_eq_sum membersPerBatch
    (member base noQuantum N modulus count batch) duration path

private abbrev memberProgram (count : Nat) :=
  let cells := frameCells base N count
  ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.program
    (callerContext base N count) (caller_noQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
    (FirstAccepted.cellRead cells.generator) (FirstAccepted.cellRead cells.target)
    (frameModulus N count modulus)

/-- Every real member is followed by the charged native pack, reset and bank reload. -/
lemma members_quantumTime_le (count : Nat) (batch : Fin count)
    (path : (members base noQuantum N modulus count batch).Path) :
    (members base noQuantum N modulus count batch).quantumTime path ≤
      ∑ index,
        let worker := member base noQuantum N modulus count batch
        let actual := Circuit.forRangeComponentPath membersPerBatch worker path index
        (memberProgram base noQuantum N modulus count).quantumTime actual.1.1 + 2 := by
  rw [Circuit.quantumTime, members_depth]
  apply Finset.sum_le_sum
  intro index _
  exact ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.round_time
    (callerContext base N count) (caller_noQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
    (FirstAccepted.cellRead (frameCells base N count).generator)
    (FirstAccepted.cellRead (frameCells base N count).target)
    (frameModulus N count modulus) (packedRef base N count batch index) _

/-- The independent complete quantum time for all actual members of one batch. -/
def membersQuantumTimeBound (N : Nat) : Nat :=
  membersPerBatch * (ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.quantumTimeBound
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) + 2)

lemma members_quantumTime_le_bound (count : Nat) (batch : Fin count)
    (path : (members base noQuantum N modulus count batch).Path) :
    (members base noQuantum N modulus count batch).quantumTime path ≤
      membersQuantumTimeBound N := by
  refine (members_quantumTime_le base noQuantum N modulus count batch path).trans ?_
  let budget := ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.quantumTimeBound
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) + 2
  calc
    _ ≤ ∑ _index : Fin membersPerBatch, budget := by
      apply Finset.sum_le_sum
      intro index _
      exact Nat.add_le_add_right
        (ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.program_quantumTime_le
          (callerContext base N count) (caller_noQuantum base noQuantum N count)
          (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
          (FirstAccepted.cellRead (frameCells base N count).generator)
          (FirstAccepted.cellRead (frameCells base N count).target)
          (frameModulus N count modulus) _) 2
    _ = _ := by simp [budget, membersQuantumTimeBound]

/-- The actual positive path visits its first batch, every later batch and the final selector. -/
lemma positive_depth (input : Input N) (laterCount : Nat)
    (duration : Resource.Event Model → Nat)
    (path : (positiveCode base noQuantum N modulus input laterCount).Path) :
    let count := laterCount + 1
    (positiveCode base noQuantum N modulus input laterCount).depth duration path =
      (((firstSource base N modulus laterCount).depth duration path.1.2.1 +
      ((prepareBank base noQuantum N modulus count).depth duration path.1.2.2.1 +
        (setupBatch base noQuantum N modulus count 0).depth duration path.1.2.2.2))) +
      (((members base noQuantum N modulus count 0).depth duration path.2.1.1 +
        (recover base noQuantum N modulus input count 0).depth duration path.2.1.2) +
        ((∑ index,
          let body := batchSuffix base noQuantum N modulus input laterCount
          (body index).depth duration
            (Circuit.forRangeComponentPath laterCount body path.2.2.1 index)) +
          (select base noQuantum N count).depth duration path.2.2.2)) := by
  rcases path with ⟨⟨allocation, draw, prepared, setup⟩, ⟨sampled, recovered⟩, later, selected⟩
  dsimp only
  simp only [positiveCode, positiveStoredCode, firstMemberPrefix, recover, Circuit.depth_seq,
    allocation_depth, Nat.zero_add, Circuit.forRange_depth_eq_sum]

/-- The one actual bank preparation contributes at most one quantum layer. -/
lemma prepareBank_quantumTime_le (count : Nat)
    (path : (prepareBank base noQuantum N modulus count).Path) :
    (prepareBank base noQuantum N modulus count).quantumTime path ≤ 1 :=
  ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.runtimePrepare_time
    (callerContext base N count) (caller_noQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) (frameModulus N count modulus) path

private def batchDepthBound (N memberBudget : Nat) : Nat :=
  Source.drawDepthBound N + (8 + 6 * (arithmeticBits N + 1)) +
    membersPerBatch * memberBudget +
    LatticeFixedBatchRecoveryMachine.runtimeDepthBound N configuration.additionalMembers

/-- The complete positive depth charges the bank preparation once and every selected actual row. -/
def positiveDepthBound (N laterCount preparationBudget memberBudget : Nat) : Nat :=
  (laterCount + 1) * batchDepthBound N memberBudget +
    preparationBudget + (3 * (laterCount + 1) + 1)

/-- Fixed lower-level upper bounds for bank preparation and one member compose with the
independent actual source, setup, recovery and selection bounds. -/
lemma positive_unitDepth_le (input : Input N) (laterCount preparationBudget memberBudget : Nat)
    (preparation : ∀ path, (prepareBank base noQuantum N modulus (laterCount + 1)).depth
      (fun _ => 1) path ≤ preparationBudget)
    (workers : ∀ batch index path,
      (member base noQuantum N modulus (laterCount + 1) batch index).depth
        (fun _ => 1) path ≤ memberBudget)
    (path : (positiveCode base noQuantum N modulus input laterCount).Path) :
    (positiveCode base noQuantum N modulus input laterCount).depth (fun _ => 1) path ≤
      positiveDepthBound N laterCount preparationBudget memberBudget := by
  change (positiveStoredCode base noQuantum N modulus laterCount).Path at path
  let count := laterCount + 1
  have rows (batch : Fin count) (chosen : (members base noQuantum N modulus count batch).Path) :
      (members base noQuantum N modulus count batch).depth (fun _ => 1) chosen ≤
        membersPerBatch * memberBudget :=
    Circuit.forRange_depth_le membersPerBatch
      (member base noQuantum N modulus count batch) memberBudget (workers batch) chosen
  have nextBound (index : Fin laterCount)
      (chosen : (batchSuffix base noQuantum N modulus input laterCount index).Path) :
      (batchSuffix base noQuantum N modulus input laterCount index).depth (fun _ => 1) chosen ≤
        batchDepthBound N memberBudget := by
    have source := Source.draw_unitDepth_le N
      (bankInput noQuantum N count (frameModulus N count modulus))
      (bankWrite noQuantum N count (parameterRef base N count index.succ))
      (bankWrite noQuantum N count (sampleRef base N count index.succ)) chosen.1
    have setup := setupBatch_unitDepth_le base noQuantum N modulus count index.succ chosen.2.1
    have membersBound := rows index.succ chosen.2.2.1
    have recovery := recover_unitDepth_le base noQuantum N modulus input count index.succ
      chosen.2.2.2
    change (nextSource base noQuantum N modulus count index.succ).depth (fun _ => 1) chosen.1 +
      ((setupBatch base noQuantum N modulus count index.succ).depth (fun _ => 1) chosen.2.1 +
        ((members base noQuantum N modulus count index.succ).depth (fun _ => 1) chosen.2.2.1 +
          (recover base noQuantum N modulus input count index.succ).depth (fun _ => 1)
            chosen.2.2.2)) ≤ batchDepthBound N memberBudget
    unfold batchDepthBound
    unfold nextSource
    omega
  have later := Circuit.forRange_depth_le laterCount
    (batchSuffix base noQuantum N modulus input laterCount)
    (batchDepthBound N memberBudget) nextBound path.2.2.1
  have first := Source.draw_unitDepth_le N (frameModulus N count modulus)
    (parameterRef base N count 0) (sampleRef base N count 0) path.1.2.1
  have bank := preparation path.1.2.2.1
  have setup := setupBatch_unitDepth_le base noQuantum N modulus count 0 path.1.2.2.2
  have sampled := rows 0 path.2.1.1
  have recovered := recover_unitDepth_le base noQuantum N modulus input count 0 path.2.1.2
  have selected : (select base noQuantum N count).depth (fun _ => 1) path.2.2.2 ≤
      3 * count + 1 :=
    FirstAccepted.Direct.Optional.Allocation.into_depth_le _ _ path.2.2.2
  have laterSummed := (Circuit.forRange_depth_eq_sum laterCount
    (batchSuffix base noQuantum N modulus input laterCount) (fun _ => 1)
    path.2.2.1).symm.le.trans later
  have expanded := positive_depth base noQuantum N modulus input laterCount (fun _ => 1) path
  refine expanded.trans_le ?_
  dsimp only
  unfold positiveDepthBound
  rw [Nat.succ_mul]
  dsimp only [count] at first bank setup sampled recovered selected
  unfold firstSource
  unfold batchDepthBound at *
  omega

/-- An independent quantum-time envelope uses actual stage times and conservative unit-depth
bounds for the surrounding classical work. -/
def batchQuantumTimeBound (N : Nat) : Nat :=
  Source.drawDepthBound N + (8 + 6 * (arithmeticBits N + 1)) + membersQuantumTimeBound N +
    LatticeFixedBatchRecoveryMachine.runtimeDepthBound N configuration.additionalMembers

private lemma nextBatch_quantumTime_le (input : Input N) (count : Nat) (batch : Fin count)
    (path : (nextBatch base noQuantum N modulus input count batch).Path) :
    (nextBatch base noQuantum N modulus input count batch).quantumTime path ≤
      batchQuantumTimeBound N := by
  have source := Source.draw_unitDepth_le N
    (bankInput noQuantum N count (frameModulus N count modulus))
    (bankWrite noQuantum N count (parameterRef base N count batch))
    (bankWrite noQuantum N count (sampleRef base N count batch)) path.1
  have setup := setupBatch_unitDepth_le base noQuantum N modulus count batch path.2.1
  have member := members_quantumTime_le_bound base noQuantum N modulus count batch path.2.2.1
  have recovery := recover_unitDepth_le base noQuantum N modulus input count batch path.2.2.2
  have drawTime := (nextSource base noQuantum N modulus count batch).quantumTime_le_unitDepth path.1
  have setupTime := (setupBatch base noQuantum N modulus count batch).quantumTime_le_unitDepth
    path.2.1
  have recoveryTime := (recover base noQuantum N modulus input count batch).quantumTime_le_unitDepth
    path.2.2.2
  change (nextSource base noQuantum N modulus count batch).quantumTime path.1 +
    ((setupBatch base noQuantum N modulus count batch).quantumTime path.2.1 +
      ((members base noQuantum N modulus count batch).quantumTime path.2.2.1 +
        (recover base noQuantum N modulus input count batch).quantumTime path.2.2.2)) ≤
    batchQuantumTimeBound N
  unfold batchQuantumTimeBound
  unfold nextSource at drawTime ⊢
  omega

/-- Quantum time of the same runtime path, including its one original bank preparation. -/
def positiveQuantumTimeBound (N count : Nat) : Nat :=
  count * batchQuantumTimeBound N + (3 * count + 1) + 1

lemma positive_quantumTime_le (input : Input N) (laterCount : Nat)
    (path : (positiveCode base noQuantum N modulus input laterCount).Path) :
    (positiveCode base noQuantum N modulus input laterCount).quantumTime path ≤
      positiveQuantumTimeBound N (laterCount + 1) := by
  let count := laterCount + 1
  have later : (∑ index,
      let body := batchSuffix base noQuantum N modulus input laterCount
      (body index).quantumTime
        (Circuit.forRangeComponentPath laterCount body path.2.2.1 index)) ≤
      laterCount * batchQuantumTimeBound N := by
    calc
      _ ≤ ∑ _index : Fin laterCount, batchQuantumTimeBound N := by
        apply Finset.sum_le_sum
        intro index _
        exact nextBatch_quantumTime_le base noQuantum N modulus input count index.succ _
      _ = _ := by simp
  have source := Source.draw_unitDepth_le N (frameModulus N count modulus)
    (parameterRef base N count 0) (sampleRef base N count 0) path.1.2.1
  have sourceTime := (firstSource base N modulus laterCount).quantumTime_le_unitDepth path.1.2.1
  have bank := prepareBank_quantumTime_le base noQuantum N modulus count path.1.2.2.1
  have setup := setupBatch_unitDepth_le base noQuantum N modulus count 0 path.1.2.2.2
  have setupTime := (setupBatch base noQuantum N modulus count 0).quantumTime_le_unitDepth
    path.1.2.2.2
  have sampled := members_quantumTime_le_bound base noQuantum N modulus count 0 path.2.1.1
  have recovery := recover_unitDepth_le base noQuantum N modulus input count 0 path.2.1.2
  have recoveryTime :=
    (recover base noQuantum N modulus input count 0).quantumTime_le_unitDepth path.2.1.2
  have selected : (select base noQuantum N count).depth (fun _ => 1) path.2.2.2 ≤
      3 * count + 1 :=
    FirstAccepted.Direct.Optional.Allocation.into_depth_le _ _ path.2.2.2
  have selectTime := (select base noQuantum N count).quantumTime_le_unitDepth path.2.2.2
  have expanded := positive_depth base noQuantum N modulus input laterCount
    Resource.Event.quantumDuration path
  change (positiveCode base noQuantum N modulus input laterCount).depth _ path ≤ _
  rw [expanded, positiveQuantumTimeBound, Nat.succ_mul]
  dsimp only
  simp only [Circuit.quantumTime] at sourceTime bank setupTime sampled recoveryTime selectTime later
  dsimp only [count] at source sourceTime bank setup setupTime sampled
  dsimp only [count] at recovery recoveryTime selected selectTime
  unfold firstSource at sourceTime ⊢
  unfold batchQuantumTimeBound at *
  omega

/-- The actual first bank prefix retains the complete traced classical and quantum work. -/
lemma firstMemberPrefix_trace (laterCount : Nat)
    (path : (firstMemberPrefix base noQuantum N modulus laterCount).Path) :
    let count := laterCount + 1
    (firstMemberPrefix base noQuantum N modulus laterCount).eventTrace path =
      (firstSource base N modulus laterCount).eventTrace path.2.1 ++
        (prepareBank base noQuantum N modulus count).eventTrace path.2.2.1 ++
        (setupBatch base noQuantum N modulus count 0).eventTrace path.2.2.2 := by
  dsimp only
  change (allocate base N (laterCount + 1)).eventTrace path.1 ++ (_ ++ (_ ++ _)) = _
  rw [allocation_trace, List.nil_append, List.append_assoc]

/-- Retained allocation and preparation happen once along the actual positive trace. -/
lemma positive_trace (input : Input N) (laterCount : Nat)
    (path : (positiveCode base noQuantum N modulus input laterCount).Path) :
    let count := laterCount + 1
    (positiveCode base noQuantum N modulus input laterCount).eventTrace path =
      (firstMemberPrefix base noQuantum N modulus laterCount).eventTrace path.1 ++
        (((members base noQuantum N modulus count 0).eventTrace path.2.1.1 ++
          (recover base noQuantum N modulus input count 0).eventTrace path.2.1.2) ++
          ((List.ofFn (fun index =>
            let body := batchSuffix base noQuantum N modulus input laterCount
            (body index).eventTrace (Circuit.forRangeComponentPath laterCount body
              path.2.2.1 index))).flatten ++
              (select base noQuantum N count).eventTrace path.2.2.2)) := by
  change (positiveStoredCode base noQuantum N modulus laterCount).Path at path
  dsimp only
  change _ ++ ((_ ++ _) ++ ((Circuit.forRange laterCount
    (batchSuffix base noQuantum N modulus input laterCount)).eventTrace path.2.2.1 ++ _)) = _
  rw [Circuit.forRange_eventTrace_eq laterCount
    (batchSuffix base noQuantum N modulus input laterCount) path.2.2.1]
  rfl

/-- The same real run accounts for one retained frame plus the maximum live stage, not a sum
of lexical scratch. -/
lemma positive_resident (input : Input N) (laterCount : Nat)
    (path : (positiveCode base noQuantum N modulus input laterCount).Path) :
    let count := laterCount + 1
    (positiveCode base noQuantum N modulus input laterCount).peakResidentSpace path =
      SpacePool.max
        (SpacePool.max (runtimeFrameSpace N count + base.residentSpace)
          (SpacePool.max ((firstSource base N modulus laterCount).peakResidentSpace path.1.2.1)
            (SpacePool.max ((prepareBank base noQuantum N modulus count).peakResidentSpace
                path.1.2.2.1)
              ((setupBatch base noQuantum N modulus count 0).peakResidentSpace path.1.2.2.2))))
        (SpacePool.max (SpacePool.max
            ((members base noQuantum N modulus count 0).peakResidentSpace path.2.1.1)
            ((recover base noQuantum N modulus input count 0).peakResidentSpace path.2.1.2))
          (SpacePool.max ((Circuit.forRange laterCount
              (batchSuffix base noQuantum N modulus input laterCount)).peakResidentSpace
                path.2.2.1)
            ((select base noQuantum N count).peakResidentSpace path.2.2.2))) := by
  rcases path with ⟨⟨allocation, draw, prepared, setup⟩, ⟨sampled, recovered⟩, later, selected⟩
  dsimp only
  simp only [positiveCode, positiveStoredCode, firstMemberPrefix, recover,
    Circuit.peakResidentSpace_seq, allocation_resident]

/-- Auxiliary accounting uses the same actual path decomposition and retained typed roles. -/
lemma positive_auxiliary (input : Input N) (laterCount : Nat)
    (path : (positiveCode base noQuantum N modulus input laterCount).Path) :
    let count := laterCount + 1
    (positiveCode base noQuantum N modulus input laterCount).peakAuxiliarySpace path =
      SpacePool.max
        (SpacePool.max (runtimeFrameSpace N count + base.auxiliarySpace)
          (SpacePool.max ((firstSource base N modulus laterCount).peakAuxiliarySpace path.1.2.1)
            (SpacePool.max ((prepareBank base noQuantum N modulus count).peakAuxiliarySpace
                path.1.2.2.1)
              ((setupBatch base noQuantum N modulus count 0).peakAuxiliarySpace path.1.2.2.2))))
        (SpacePool.max (SpacePool.max
            ((members base noQuantum N modulus count 0).peakAuxiliarySpace path.2.1.1)
            ((recover base noQuantum N modulus input count 0).peakAuxiliarySpace path.2.1.2))
          (SpacePool.max ((Circuit.forRange laterCount
              (batchSuffix base noQuantum N modulus input laterCount)).peakAuxiliarySpace
                path.2.2.1)
            ((select base noQuantum N count).peakAuxiliarySpace path.2.2.2))) := by
  rcases path with ⟨⟨allocation, draw, prepared, setup⟩, ⟨sampled, recovered⟩, later, selected⟩
  dsimp only
  simp only [positiveCode, positiveStoredCode, firstMemberPrefix, recover,
    Circuit.peakAuxiliarySpace_seq, allocation_auxiliary]

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
