/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Resources
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Source.Space
import all
  QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Space
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.Space

/-! # Independent simultaneous space of the complete stored-input RSA run -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling ShortDLP.CompiledMAU.Recycling.Measured
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime

noncomputable section

private abbrev SourceScratch (N : Nat) :=
  ShorStyle.Canonical.Sampler.Program.additionalSpace .quantum
    (ShorStyle.Canonical.modulusBits N)

private abbrev SetupScratch (N : Nat) :=
  ClassicalRoutines.Modular.NativePower.powerSpace .quantum (arithmeticBits N)

private abbrev RoundScratch (N : Nat) :=
  Member.Trial.roundScratch (arithmeticBits N)

private abbrev RecoveryScratch (N : Nat) :=
  LatticeFixedBatchRecoveryMachine.additionalSpace (model := Model) N

private abbrev SelectScratch (N : Nat) :=
  FirstAccepted.Direct.Optional.Allocation.scratchSpace .quantum (modulusBits N)

/-- Chronologically disjoint native scopes are charged at their simultaneous maximum. -/
def runtimeScratchSpace (N : Nat) : SpacePool .quantum :=
  SpacePool.max (SourceScratch N) (SpacePool.max (SetupScratch N)
    (SpacePool.max (RoundScratch N) (SpacePool.max (RecoveryScratch N) (SelectScratch N))))

private lemma sourceScratch_le (N : Nat) : SourceScratch N ≤ runtimeScratchSpace N :=
  SpacePool.le_max_left _ _

private lemma setupScratch_le (N : Nat) : SetupScratch N ≤ runtimeScratchSpace N :=
  (SpacePool.le_max_left _ _).trans (SpacePool.le_max_right _ _)

private lemma roundScratch_le (N : Nat) : RoundScratch N ≤ runtimeScratchSpace N :=
  (SpacePool.le_max_left _ _).trans
    ((SpacePool.le_max_right _ _).trans (SpacePool.le_max_right _ _))

/-- Read-only access to the stored modulus fits the original RSA scratch allowance. -/
private lemma recoveryScratch_le (N : Nat) :
    LatticeFixedBatchRecoveryMachine.runtimeRecoverySpace .quantum N ≤ runtimeScratchSpace N := by
  have fits : RecoveryScratch N ≤ runtimeScratchSpace N :=
    (SpacePool.le_max_left _ _).trans ((SpacePool.le_max_right _ _).trans
      ((SpacePool.le_max_right _ _).trans (SpacePool.le_max_right _ _)))
  refine le_trans ?_ fits
  unfold RecoveryScratch LatticeFixedBatchRecoveryMachine.runtimeRecoverySpace
    LatticeFixedBatchRecoveryMachine.additionalSpace
  refine add_le_add_right ?_ _
  intro axis
  cases axis <;>
    simp [Modular.NativePower.Runtime.Borrowed.scratch, Modular.NativePower.powerSpace,
      SpacePool.ofShape, CShape.bitWidth]
  omega

private lemma selectScratch_le (N : Nat) : SelectScratch N ≤ runtimeScratchSpace N :=
  (SpacePool.le_max_right _ _).trans ((SpacePool.le_max_right _ _).trans
    ((SpacePool.le_max_right _ _).trans (SpacePool.le_max_right _ _)))

private lemma reloadScratch_le (N : Nat) :
    Member.Trial.reloadScratch (arithmeticBits N) ≤ runtimeScratchSpace N :=
  (SpacePool.le_max_right _ _).trans ((SpacePool.le_max_right _ _).trans (roundScratch_le N))

variable {batchExtra : Nat} [configuration : Configuration batchExtra]

/-- The retained operand frame, measured words and sole bank stay live together. -/
def runtimeLiveSpace (N count : Nat) : SpacePool .quantum :=
  let width := arithmeticBits N
  runtimeFrameSpace N count +
    SpacePool.ofQuantumLayout (MAU.Multiplication.Gidney.Measured.Physical.qubits width).toQuantum +
    (resultBits (shortLogBits N) (tradeoffBits N) + (width - 2)) •
      SpacePool.ofShape (.finite 2)

/-- The empty original path allocates only its optional output. -/
def runtimeSpaceLimit (N : Nat) : Nat → SpacePool .quantum
  | 0 => NativeRetryEmpty.additionalSpace N
  | laterCount + 1 => runtimeLiveSpace N (laterCount + 1) + runtimeScratchSpace N

private def FitsSpace {pre post : RuntimeCtx .quantum} (code : Circuit Model pre post)
    (resident auxiliary : SpacePool .quantum) : Prop :=
  ∀ path, code.peakResidentSpace path ≤ resident ∧ code.peakAuxiliarySpace path ≤ auxiliary

omit configuration in
private lemma FitsSpace.seq {pre mid post : RuntimeCtx .quantum}
    (first : Circuit Model pre mid) (next : Circuit Model mid post)
    {resident auxiliary : SpacePool .quantum}
    (firstBound : FitsSpace first resident auxiliary)
    (nextBound : FitsSpace next resident auxiliary) :
    FitsSpace (first.seq next) resident auxiliary := fun path =>
  ⟨(Circuit.peakResidentSpace_seq first next path).trans_le
      (SpacePool.max_le (firstBound path.1).1 (nextBound path.2).1),
    (Circuit.peakAuxiliarySpace_seq first next path).trans_le
      (SpacePool.max_le (firstBound path.1).2 (nextBound path.2).2)⟩

omit configuration in
private lemma FitsSpace.forRange {ctx : RuntimeCtx .quantum}
    (count : Nat) (body : Fin count → Circuit Model ctx ctx)
    {resident auxiliary : SpacePool .quantum}
    (initialResident : ctx.residentSpace ≤ resident)
    (initialAuxiliary : ctx.auxiliarySpace ≤ auxiliary)
    (child : ∀ i, FitsSpace (body i) resident auxiliary) :
    FitsSpace (Circuit.forRange count body) resident auxiliary := fun path =>
  ⟨Circuit.forRange_resident_le count body resident initialResident (fun i p => (child i p).1) path,
    Circuit.forRange_auxiliary_le count body auxiliary initialAuxiliary (fun i p => (child i p).2)
      path⟩

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

private abbrev Ready (count : Nat) := bankContext base noQuantum N count

private abbrev resident (count : Nat) :=
  (Ready base noQuantum N count).residentSpace + runtimeScratchSpace N

private abbrev auxiliary (count : Nat) :=
  (Ready base noQuantum N count).auxiliarySpace + runtimeScratchSpace N

private abbrev BankFits {pre post : RuntimeCtx .quantum} (count : Nat)
    (code : Circuit Model pre post) :=
  FitsSpace code (resident base noQuantum N count) (auxiliary base noQuantum N count)

private lemma ready_resident (count : Nat) :
    (Ready base noQuantum N count).residentSpace =
      base.residentSpace + runtimeLiveSpace N count := by
  change (ShortDLP.CompiledMAU.Recycling.Measured.context (callerContext base N count)
    (caller_noQuantum base noQuantum N count) (shortLogBits N) (tradeoffBits N)
    (arithmeticBits N)).residentSpace = _
  rw [ShortDLP.CompiledMAU.Recycling.Measured.context_resident, callerContext_resident]
  dsimp only [runtimeLiveSpace]
  ac_rfl

private lemma ready_auxiliary (count : Nat) :
    (Ready base noQuantum N count).auxiliarySpace =
      base.auxiliarySpace + runtimeLiveSpace N count := by
  change (ShortDLP.CompiledMAU.Recycling.Measured.context (callerContext base N count)
    (caller_noQuantum base noQuantum N count) (shortLogBits N) (tradeoffBits N)
    (arithmeticBits N)).auxiliarySpace = _
  rw [ShortDLP.CompiledMAU.Recycling.Measured.context, MeasurementCells.context_auxiliarySpace]
  change _ +
    (SpacePool.ofQuantumLayout
      (MAU.Multiplication.Gidney.Measured.Physical.qubits (arithmeticBits N)).toQuantum +
      (callerContext base N count).auxiliarySpace) = _
  rw [callerContext_auxiliary]
  dsimp only [runtimeLiveSpace]
  ac_rfl

private lemma frame_le_live (count : Nat) : runtimeFrameSpace N count ≤ runtimeLiveSpace N count :=
  fun _ => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

private lemma caller_resident_le (count : Nat) :
    (callerContext base N count).residentSpace ≤ (Ready base noQuantum N count).residentSpace := by
  rw [callerContext_resident, ready_resident, add_comm (runtimeFrameSpace N count)]
  exact add_le_add le_rfl (frame_le_live N count)

private lemma caller_auxiliary_le (count : Nat) :
    (callerContext base N count).auxiliarySpace ≤
      (Ready base noQuantum N count).auxiliarySpace := by
  rw [callerContext_auxiliary, ready_auxiliary, add_comm (runtimeFrameSpace N count)]
  exact add_le_add le_rfl (frame_le_live N count)

private lemma firstSource_space (laterCount : Nat) :
    BankFits base noQuantum N (laterCount + 1) (firstSource base N modulus laterCount) := by
  intro path
  exact ⟨(Source.draw_resident_le N _ _ _ path).trans
      (add_le_add (caller_resident_le base noQuantum N _) (sourceScratch_le N)),
    (Source.draw_auxiliary_le N _ _ _ path).trans
      (add_le_add (caller_auxiliary_le base noQuantum N _) (sourceScratch_le N))⟩

private lemma nextSource_space (count : Nat) (batch : Fin count) :
    BankFits base noQuantum N count (nextSource base noQuantum N modulus count batch) := by
  intro path
  exact ⟨(Source.draw_resident_le N _ _ _ path).trans (add_le_add_right (sourceScratch_le N) _),
    (Source.draw_auxiliary_le N _ _ _ path).trans (add_le_add_right (sourceScratch_le N) _)⟩

private lemma prepareBank_space (count : Nat) :
    BankFits base noQuantum N count (prepareBank base noQuantum N modulus count) := by
  intro path
  have first := Preparation.runtimePrepare_resident (callerContext base N count)
    (caller_noQuantum base noQuantum N count) (shortLogBits N) (tradeoffBits N)
    (arithmeticBits N) (frameModulus N count modulus) path
  have second := Preparation.runtimePrepare_auxiliary (callerContext base N count)
    (caller_noQuantum base noQuantum N count) (shortLogBits N) (tradeoffBits N)
    (arithmeticBits N) (frameModulus N count modulus) path
  constructor
  · refine first.trans_le ?_
    split
    · exact le_add_of_nonneg_right zero_le
    · rw [← add_assoc]
      change Member.Trial.reloadScratch (arithmeticBits N) + _ ≤ _
      rw [add_comm (Member.Trial.reloadScratch (arithmeticBits N))]
      exact add_le_add_right (reloadScratch_le N) _
  · refine second.trans_le ?_
    split
    · exact le_add_of_nonneg_right zero_le
    · rw [← add_assoc]
      change Member.Trial.reloadScratch (arithmeticBits N) + _ ≤ _
      rw [add_comm (Member.Trial.reloadScratch (arithmeticBits N))]
      exact add_le_add_right (reloadScratch_le N) _

private lemma setupBatch_space (count : Nat) (batch : Fin count) :
    BankFits base noQuantum N count (setupBatch base noQuantum N modulus count batch) := by
  intro path
  exact ⟨(Trial.setup_resident_le _ _ _ path).trans (add_le_add_right (setupScratch_le N) _),
    (Trial.setup_auxiliary_le _ _ _ path).trans (add_le_add_right (setupScratch_le N) _)⟩

private lemma member_space (count : Nat) (batch : Fin count) (index : Fin membersPerBatch) :
    BankFits base noQuantum N count (member base noQuantum N modulus count batch index) := by
  intro path
  let cells := frameCells base N count
  let frame := callerContext base N count
  let noWires := caller_noQuantum base noQuantum N count
  let generator := FirstAccepted.cellRead cells.generator
  let target := FirstAccepted.cellRead cells.target
  let input := frameModulus N count modulus
  let output := packedRef base N count batch index
  have ops := Member.Trial.round_resident_le frame noWires (shortLogBits N) (tradeoffBits N)
    (arithmeticBits N) generator target input output path
  have scratch := Member.Trial.round_auxiliary_le frame noWires (shortLogBits N) (tradeoffBits N)
    (arithmeticBits N) generator target input output path
  exact ⟨ops.trans ((add_le_add_left (roundScratch_le N) _).trans_eq (add_comm _ _)),
    scratch.trans ((add_le_add_left (roundScratch_le N) _).trans_eq (add_comm _ _))⟩

private lemma members_space (count : Nat) (batch : Fin count) :
    BankFits base noQuantum N count (members base noQuantum N modulus count batch) :=
  FitsSpace.forRange membersPerBatch (member base noQuantum N modulus count batch)
    (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_right zero_le)
    (member_space base noQuantum N modulus count batch)

private lemma recover_space (input : Input N) (count : Nat) (batch : Fin count) :
    BankFits base noQuantum N count (recover base noQuantum N modulus input count batch) := by
  intro path
  have first := LatticeFixedBatchRecoveryMachine.runtimeInto_resident_le input _ _ _ _ path
  have second := LatticeFixedBatchRecoveryMachine.runtimeInto_auxiliary_le input _ _ _ _ path
  exact ⟨first.trans ((add_le_add_left (recoveryScratch_le N) _).trans_eq (add_comm _ _)),
    second.trans ((add_le_add_left (recoveryScratch_le N) _).trans_eq (add_comm _ _))⟩

private lemma select_space (count : Nat) :
    BankFits base noQuantum N count (select base noQuantum N count) := by
  intro path
  exact ⟨(FirstAccepted.Direct.Optional.Allocation.into_resident_le _ _ path).trans
      (add_le_add_right (selectScratch_le N) _),
    (FirstAccepted.Direct.Optional.Allocation.into_auxiliary_le _ _ path).trans
      (add_le_add_right (selectScratch_le N) _)⟩

private lemma allocate_space (count : Nat) :
    BankFits base noQuantum N count (allocate base N count) := by
  intro path
  refine ⟨(allocation_resident base N count path).trans_le ?_,
    (allocation_auxiliary base N count path).trans_le ?_⟩
  · rw [← callerContext_resident]
    exact (caller_resident_le base noQuantum N count).trans (le_add_of_nonneg_right zero_le)
  · rw [← callerContext_auxiliary]
    exact (caller_auxiliary_le base noQuantum N count).trans (le_add_of_nonneg_right zero_le)

private lemma prefix_space (laterCount : Nat) :
    BankFits base noQuantum N (laterCount + 1)
      (firstMemberPrefix base noQuantum N modulus laterCount) :=
  FitsSpace.seq _ _ (allocate_space base noQuantum N _)
    (FitsSpace.seq _ _ (firstSource_space base noQuantum N modulus laterCount)
      (FitsSpace.seq _ _ (prepareBank_space base noQuantum N modulus _)
        (setupBatch_space base noQuantum N modulus _ 0)))

private lemma nextBatch_space (input : Input N) (count : Nat) (batch : Fin count) :
    BankFits base noQuantum N count (nextBatch base noQuantum N modulus input count batch) :=
  FitsSpace.seq _ _ (nextSource_space base noQuantum N modulus count batch)
    (FitsSpace.seq _ _ (setupBatch_space base noQuantum N modulus count batch)
      (FitsSpace.seq _ _ (members_space base noQuantum N modulus count batch)
        (recover_space base noQuantum N modulus input count batch)))

private lemma positive_space (input : Input N) (laterCount : Nat) :
    BankFits base noQuantum N (laterCount + 1)
      (positiveCode base noQuantum N modulus input laterCount) :=
  let count := laterCount + 1
  have later := FitsSpace.forRange laterCount
    (fun index => nextBatch base noQuantum N modulus input count index.succ)
    (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_right zero_le)
    (fun index => nextBatch_space base noQuantum N modulus input count index.succ)
  FitsSpace.seq _ _ (prefix_space base noQuantum N modulus laterCount)
    (FitsSpace.seq _ _ (FitsSpace.seq _ _ (members_space base noQuantum N modulus count 0)
      (recover_space base noQuantum N modulus input count 0))
      (FitsSpace.seq _ _ later (select_space base noQuantum N count)))

private lemma resident_budget (count : Nat) :
    resident base noQuantum N count = base.residentSpace +
      (runtimeLiveSpace N count + runtimeScratchSpace N) := by
  unfold resident
  rw [ready_resident, add_assoc]

private lemma auxiliary_budget (count : Nat) :
    auxiliary base noQuantum N count = base.auxiliarySpace +
      (runtimeLiveSpace N count + runtimeScratchSpace N) := by
  unfold auxiliary
  rw [ready_auxiliary, add_assoc]

/-- The exact same stored-input code fits an independent physical allocation on both axes. -/
lemma run_space (input : Input N) (count : Nat)
    (path : (run base noQuantum N modulus input count).code.Path) :
    (run base noQuantum N modulus input count).code.peakResidentSpace path ≤
      base.residentSpace + runtimeSpaceLimit N count ∧
    (run base noQuantum N modulus input count).code.peakAuxiliarySpace path ≤
      base.auxiliarySpace + runtimeSpaceLimit N count := by
  cases count with
  | zero =>
      exact ⟨(NativeRetryEmpty.code_resident base N path).le,
        (NativeRetryEmpty.code_auxiliary base N path).le⟩
  | succ laterCount =>
      obtain ⟨first, second⟩ := positive_space base noQuantum N modulus input laterCount path
      exact ⟨first.trans_eq (resident_budget base noQuantum N (laterCount + 1)),
        second.trans_eq (auxiliary_budget base noQuantum N (laterCount + 1))⟩

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
