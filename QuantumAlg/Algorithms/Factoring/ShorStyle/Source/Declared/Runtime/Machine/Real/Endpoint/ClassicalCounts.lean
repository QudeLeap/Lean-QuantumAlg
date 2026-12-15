/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Coordinates
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Scalar
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight

/-! # Scalar classical work of the actual capacity Shor paths -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine

open ClassicalRoutines

noncomputable section

local notation "OpCount" => ResourcePool.weightedCount Resource.Event.classicalOperationWeight

private lemma max_ops_le {model : ExecutionModel} (left right : ResourcePool model) :
    OpCount (ResourcePool.max left right) ≤ OpCount left + OpCount right :=
  (ResourcePool.weightedCount_mono _ (ResourcePool.max_le
    (Multiset.le_add_right left right) (Multiset.le_add_left right left))).trans_eq
      (ResourcePool.weightedCount_add _ left right)

private lemma gcd_ops (width operandWidth : Nat) :
    OpCount (NumberTheory.GCD.nativeEnvelope (CapacityQuery.model width) operandWidth) =
      10 * operandWidth + 10 := by
  simp [NumberTheory.GCD.nativeEnvelope, NumberTheory.GCD.initializationEvents,
    NumberTheory.GCD.remainderEvents, ResourcePool.scale, Resource.Event.classicalOperationWeight,
    ClassicalAlgorithms.NumberTheory.Euclid.gcdFuel]
  omega

private lemma sample_ops (width : Nat) :
    OpCount (Sampler.Capacity.drawBudget (model := CapacityQuery.model width) width) =
      2 * width ^ 2 + 54 * width + 186 := by
  simp [Sampler.Capacity.drawBudget, Sampler.Capacity.prepareBudget,
    Sampler.Capacity.slotBudget, Sampler.Capacity.prefixBudget, Sampler.Capacity.charge,
    Sampler.Capacity.Mask.eventBudget, Sampler.Capacity.Mask.initializedBudget,
    Sampler.Capacity.Mask.roundBudget, Sampler.Capacity.Mask.takenBudget,
    Sampler.Capacity.Mask.event, BitWidth.Clog.envelope, BitWidth.Clog.roundEnvelope,
    BitWidth.Clog.compareEnvelope, BitWidth.Clog.comparisonEvent, BitWidth.Clog.incrementEvent,
    ConstantWord.envelope, ConstantWord.bitEnvelope, ConstantWord.shiftEvent,
    ConstantWord.incrementEvent, TerminalDecode.envelope, TerminalDecode.bitEnvelope,
    TerminalDecode.shiftEvent, TerminalDecode.incrementEvent, FirstAccepted.nativeEnvelope,
    FirstAccepted.copyEvents, FirstAccepted.decisionEvents, Sampler.Proposal.comparisonEvents,
    Sampler.Decision.nativeEnvelope, Sampler.Decision.initializationEvents,
    Sampler.Decision.acceptedEnvelope, Sampler.Decision.comparisonEvents,
    Sampler.Decision.resultEnvelope, Sampler.Decision.unitEvents, Sampler.Decision.factorEvents,
    gcd_ops, ResourcePool.scale, Resource.Event.classicalOperationWeight, residueProposalCount]
  ring

private lemma power_ops (width bits : Nat) :
    OpCount (Modular.NativePower.Runtime.eventEnvelope (CapacityQuery.model width) width bits) =
      6 * bits + 4 := by
  simp [Modular.NativePower.Runtime.eventEnvelope, Modular.NativePower.exponentEnvelope,
    Modular.NativePower.bitEnvelope, Modular.NativePower.multiplyEnvelope, ResourcePool.scale,
    Resource.Event.classicalOperationWeight]
  omega

private lemma order_choice_ops (width bits : Nat) :
    OpCount (OrderRecovery.Native.selectionEnvelope (CapacityQuery.model width) bits) ≤ 8 := by
  unfold OrderRecovery.Native.selectionEnvelope
  refine (max_ops_le _ _).trans ?_
  simp [OrderRecovery.Native.rejectionEvents, OrderRecovery.Native.acceptanceEvents,
    Resource.Event.classicalOperationWeight]

private lemma order_visit_ops (width bits : Nat) :
    OpCount (OrderRecovery.Native.Runtime.visitEnvelope (CapacityQuery.model width) width bits) ≤
      6 * bits + 18 := by
  have chosen := order_choice_ops width bits
  simp [OrderRecovery.Native.Runtime.visitEnvelope, OrderRecovery.Native.candidateEvents,
    OrderRecovery.Native.validationEvents, power_ops, Resource.Event.classicalOperationWeight]
  omega

private lemma order_ops (width bits : Nat) :
    OpCount (OrderRecovery.Native.Runtime.eventEnvelope (CapacityQuery.model width) width bits) ≤
      12 * (bits + 1) ^ 2 + 40 * (bits + 1) + 4 := by
  have each := Nat.mul_le_mul_left (2 * (bits + 1)) (order_visit_ops width (bits + 1))
  simp [OrderRecovery.Native.Runtime.eventEnvelope, OrderRecovery.Native.initializationEnvelope,
    TerminalDecode.envelope, TerminalDecode.bitEnvelope, TerminalDecode.shiftEvent,
    TerminalDecode.incrementEvent, ConstantWord.envelope, ConstantWord.bitEnvelope,
    ConstantWord.shiftEvent, ConstantWord.incrementEvent, ResourcePool.scale,
    Resource.Event.classicalOperationWeight]
  nlinarith

private lemma verification_ops (width : Nat) :
    OpCount (CapacityRecovery.verificationBudget (model := CapacityQuery.model width) width) =
      7 := by
  simp [CapacityRecovery.verificationBudget, PaidVerification.eventBudget,
    NumberTheory.FactorRange.eventBudget, NumberTheory.FactorRange.events,
    NumberTheory.NatModCheck.eventEnvelope, CapacityRecovery.packVerifiedBudget,
    CapacityRecovery.packBudget, CapacityRecovery.charge, Resource.Event.classicalOperationWeight]

private lemma adjacent_ops (width : Nat) (successor : Bool) :
    OpCount (CapacityRecovery.adjacentBudget (model := CapacityQuery.model width) successor width) ≤
      10 * (width + 1) + (if successor then 13 else 14) := by
  cases successor <;>
    simp [CapacityRecovery.adjacentBudget, FactorRecovery.NativeAdjacentWord.eventEnvelope,
      gcd_ops, CapacityRecovery.charge, Resource.Event.classicalOperationWeight] <;> omega

private lemma select_ops (width : Nat) :
    OpCount (CapacityRecovery.selectionBudget (model := CapacityQuery.model width) width) ≤
      20 * (width + 1) + 41 := by
  let verified := PaidVerification.eventBudget (model := CapacityQuery.model width) (width + 1)
  let packed := CapacityRecovery.packVerifiedBudget (model := CapacityQuery.model width) width
  let left := CapacityRecovery.adjacentBudget (model := CapacityQuery.model width) false width
  let right := CapacityRecovery.adjacentBudget (model := CapacityQuery.model width) true width
  let verifyPack := CapacityRecovery.verificationBudget (model := CapacityQuery.model width) width
  have first := adjacent_ops width false
  have next := adjacent_ops width true
  have called := verification_ops width
  have alternatives := max_ops_le packed (right + verifyPack)
  have packCount : OpCount packed = 2 := by
    simp [packed, CapacityRecovery.packVerifiedBudget, CapacityRecovery.packBudget,
      CapacityRecovery.charge, Resource.Event.classicalOperationWeight]
  have verifyCount : OpCount verified = 5 := by
    simp [verified, PaidVerification.eventBudget, NumberTheory.FactorRange.eventBudget,
      NumberTheory.FactorRange.events, NumberTheory.NatModCheck.eventEnvelope,
      Resource.Event.classicalOperationWeight]
  change OpCount (left + (verified + ResourcePool.max packed (right + verifyPack))) ≤ _
  simp only [ResourcePool.weightedCount_add, packCount, verifyCount] at alternatives ⊢
  change OpCount left ≤ _ at first
  change OpCount right ≤ _ at next
  change OpCount verifyPack = _ at called
  simp only [Bool.false_eq_true, ite_false, ite_true] at first next
  omega

private lemma half_ops (width : Nat) :
    OpCount (CapacityRecovery.halfBudget (model := CapacityQuery.model width) width) ≤
      6 * (2 * width + 1) + 20 * (width + 1) + 46 := by
  have selected := select_ops width
  simp [CapacityRecovery.halfBudget, CapacityRecovery.orderWidth, CapacityRecovery.charge,
    Resource.Event.classicalOperationWeight, power_ops]
  omega

private lemma prefix_ops (width : Nat) :
    OpCount (CapacityRecovery.prefixBudget (model := CapacityQuery.model width) width) ≤
      48 * width ^ 2 + 128 * width + 58 := by
  have continued := order_ops width (2 * width)
  simp [CapacityRecovery.prefixBudget, CapacityRecovery.orderWidth, CapacityRecovery.charge,
    Resource.Event.classicalOperationWeight]
  nlinarith

private lemma odd_ops (width : Nat) :
    OpCount (CapacityRecovery.oddBudget (model := CapacityQuery.model width) width) ≤
      48 * width ^ 2 + 160 * width + 145 := by
  let early := CapacityRecovery.earlyBudget (model := CapacityQuery.model width) width
  let prepared := CapacityRecovery.prefixBudget (model := CapacityQuery.model width) width
  let guard := CapacityRecovery.guardBudget (model := CapacityQuery.model width) width
  let half := CapacityRecovery.halfBudget (model := CapacityQuery.model width) width
  let reject := CapacityRecovery.rejectBudget (model := CapacityQuery.model width) width
  have earlyCount : OpCount early = 8 := by
    simp [early, CapacityRecovery.earlyBudget, CapacityRecovery.charge, verification_ops,
      Resource.Event.classicalOperationWeight]
  have guarded : OpCount guard = 5 := by
    simp [guard, CapacityRecovery.guardBudget, CapacityRecovery.charge,
      Resource.Event.classicalOperationWeight]
  have rejected : OpCount reject = 2 := by
    simp [reject, CapacityRecovery.rejectBudget, CapacityRecovery.packBudget,
      CapacityRecovery.charge, Resource.Event.classicalOperationWeight]
  have accepted := half_ops width
  have started := prefix_ops width
  have checked := max_ops_le half reject
  have arms := max_ops_le early (prepared + (guard + ResourcePool.max half reject))
  change OpCount (ResourcePool.max early (prepared + (guard + ResourcePool.max half reject))) ≤ _
  change OpCount half ≤ _ at accepted
  change OpCount prepared ≤ _ at started
  simp only [ResourcePool.weightedCount_add, earlyCount, guarded, rejected] at checked arms
  omega

private lemma recovery_ops (width : Nat) :
    OpCount (CapacityRecovery.eventBudget (model := CapacityQuery.model width) width) ≤
      48 * width ^ 2 + 164 * width + 157 := by
  let odd := CapacityRecovery.oddBudget (model := CapacityQuery.model width) width
  let even := CapacityRecovery.evenBudget (model := CapacityQuery.model width) width
  have alternatives := max_ops_le odd even
  have oddCount := odd_ops width
  change OpCount odd ≤ _ at oddCount
  have evenCount : OpCount even = 2 * (width + 1) + 7 := by
    simp [even, CapacityRecovery.evenBudget, verification_ops, ConstantWord.envelope,
      ConstantWord.bitEnvelope, ConstantWord.shiftEvent, ConstantWord.incrementEvent,
      ResourcePool.scale, Resource.Event.classicalOperationWeight]
    omega
  have combined : OpCount (ResourcePool.max
      (CapacityRecovery.oddBudget (model := CapacityQuery.model width) width)
      (CapacityRecovery.evenBudget (model := CapacityQuery.model width) width)) ≤
      (48 * width ^ 2 + 160 * width + 145) + (2 * (width + 1) + 7) :=
    alternatives.trans (Nat.add_le_add oddCount evenCount.le)
  unfold CapacityRecovery.eventBudget
  simp [CapacityRecovery.charge, Resource.Event.classicalOperationWeight,
    ConstantWord.envelope, ConstantWord.bitEnvelope, ConstantWord.shiftEvent,
    ConstantWord.incrementEvent, ResourcePool.scale]
  omega

private lemma round_ops (width : Nat) :
    OpCount (CapacityRound.eventBudget width) ≤ 50 * width ^ 2 + 218 * width + 347 := by
  have recovered := recovery_ops width
  simp [CapacityRound.eventBudget, CapacityRound.observationBudget, sample_ops,
    CapacityRound.readoutBudget, CapacityRound.resetBudget, CapacityRound.feedbackBudget,
    DeclaredSource.eventEnvelope, FirstAccepted.Direct.copyTrace,
    Resource.Event.classicalOperationWeight]
  omega

/-- The actual extended-width arithmetic fits the old classical ceiling at legal capacities. -/
lemma eventBudget_classical (width count : Nat) (legal : 2 ≤ width) :
    OpCount (eventBudget width count) ≤ count * (56 * width ^ 2 + 222 * width + 316) + 2 := by
  have square : 4 ≤ width ^ 2 := Nat.pow_le_pow_left legal 2
  have perRound := (round_ops width).trans (show
    50 * width ^ 2 + 218 * width + 347 ≤ 56 * width ^ 2 + 222 * width + 316 by omega)
  simp [eventBudget, CapacityLoop.eventBudget, initialBudget, CapacityLoop.terminalBudget,
    Resource.Event.classicalOperationWeight, ResourcePool.scale]
  have total := Nat.mul_le_mul_left count perRound
  omega

private def remainingUnitWeight {model : ExecutionModel} : Resource.Event model → Nat
  | .classicalQuery _ => 1
  | .preparation _ => 1
  | .measurement _ => 1
  | _ => 0

private lemma unit_weight_split {model : ExecutionModel} (budget : ResourcePool model) :
    ResourcePool.weightedCount (fun _ => 1) budget =
      (OpCount budget + ResourcePool.weightedCount Resource.Event.quantumDuration budget) +
        ResourcePool.weightedCount remainingUnitWeight budget := by
  induction budget using Multiset.induction_on with
  | empty => rfl
  | cons event rest induction =>
      cases event <;>
        simp only [ResourcePool.weightedCount, Multiset.map_cons, Multiset.sum_cons,
          Resource.Event.classicalOperationWeight, Resource.Event.quantumDuration,
          remainingUnitWeight] at induction ⊢ <;> omega

private lemma remaining_zero {model : ExecutionModel} (budget : ResourcePool model)
    (outside : ∀ event : Resource.Event model,
      (∀ label, Resource.Event.classicalOperation label ≠ event) →
        ResourcePool.count event budget = 0) :
    ResourcePool.weightedCount remainingUnitWeight budget = 0 := by
  apply ResourcePool.weightedCount_eq_zero_of_mem
  intro event present
  by_cases someClassical : ∃ label, event = .classicalOperation label
  · obtain ⟨label, rfl⟩ := someClassical
    rfl
  · have none : ∀ label, Resource.Event.classicalOperation label ≠ event :=
      fun label same => someClassical ⟨label, same.symm⟩
    have absent : event ∉ budget := Multiset.count_eq_zero.mp (outside event none)
    exact False.elim (absent present)

private lemma remaining_ledger (width count : Nat) :
    ResourcePool.weightedCount remainingUnitWeight (eventBudget width count) =
      3 * width + count * (5 * width) := by
  have sample := remaining_zero (Sampler.Capacity.drawBudget (model := CapacityQuery.model width)
    width) (sampler_nonclassical width)
  have recover := remaining_zero (CapacityRecovery.eventBudget (model := CapacityQuery.model width)
    width) (recovery_nonclassical width)
  simp [eventBudget, initialBudget, CapacityLoop.eventBudget, CapacityLoop.terminalBudget,
    CapacityRound.eventBudget, CapacityRound.observationBudget, CapacityRound.resetBudget,
    CapacityRound.readoutBudget, CapacityRound.feedbackBudget, DeclaredSource.eventEnvelope,
    FirstAccepted.Direct.copyTrace, remainingUnitWeight, ResourcePool.scale, sample, recover]
  ring

/-- Unit durations also charge the same actual preparation, reset and classical arithmetic. -/
lemma runAtCount_unitDepth_le (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (width : Nat) (positive : 0 < width) (legal : 2 ≤ width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) (count : Nat)
    (path : (runAtCount base noQuantum width positive modulus count).code.Path) :
    (runAtCount base noQuantum width positive modulus count).code.depth (fun _ => 1) path ≤
      3 * width + count * (66 * width ^ 2 + 232 * width + 317) + 2 := by
  have bound := runAtCount_depth_le base noQuantum width positive modulus count (fun _ => 1) path
  rw [unit_weight_split, quantum_time_ledger, remaining_ledger] at bound
  refine bound.trans ((Nat.add_le_add_right
    (Nat.add_le_add_right (eventBudget_classical width count legal) _) _).trans ?_)
  exact le_of_eq (by ring)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine
