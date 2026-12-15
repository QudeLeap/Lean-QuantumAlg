/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Counts
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Resources

/-! # A scalar bound for the distinct native operations of actual borrowed-modulus recovery -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

open Execution ClassicalRoutines ClassicalRoutines.Modular.NativePower LatticeRecoveryResources

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]

private lemma nativePower_card (width exponent : Nat) :
    (Runtime.eventEnvelope model width exponent).card = 4 + 6 * exponent := by
  simp only [Runtime.eventEnvelope, exponentEnvelope, bitEnvelope, multiplyEnvelope,
    ResourcePool.scale, ResourcePool.singleton, Multiset.card_add, Multiset.card_nsmul,
    Multiset.card_replicate]
  omega

private lemma runtimeSetup_card (source width : Nat) :
    (LatticeCandidateModularSetup.runtimeSetupEnvelope model source width).card = 9 + 6 * width :=
  calc
    _ = 5 + (4 + 6 * width) := by
      rw [LatticeCandidateModularSetup.runtimeSetupEnvelope, Multiset.card_add, nativePower_card]
      rfl
    _ = _ := by omega

private lemma runtime_slot_card_le (width modulus : Nat) (offset : NumberTheory.IntegerPoint3)
    (offsetBound : offset.1.natAbs + offset.2.1.natAbs + offset.2.2.natAbs ≤ 110) :
    (LatticeCandidateSlotMachine.runtimeEventEnvelope model width modulus offset).card ≤
      178 + 6 * width := by
  have prefixLength := LatticeRecoveryResources.prefixTrace_length (model := model) width offset
  have signBudget := LatticeRecoveryResources.exponentEnvelope_card_le (model := model) width
  unfold LatticeOffsetMaterializer.operationCount at prefixLength
  simp only [LatticeCandidateSlotMachine.runtimeEventEnvelope,
    LatticeCandidatePowerMachine.runtimeEventEnvelope, Multiset.card_add, nativePower_card,
    ResourcePool.ofList, Multiset.coe_card, ResourcePool.singleton, Multiset.card_replicate,
    LatticeNearTargetScale.scaleTrace, LatticeNearTargetScale.copyScaleTrace,
    LatticeCandidateSelector.candidateSelectorEventEnvelope,
    LatticeCandidateSelector.eligibilityTrace,
    FirstAccepted.Direct.copyTrace, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

private lemma runtime_offsets_card_le (width modulus : Nat)
    (items : List NumberTheory.IntegerPoint3)
    (bounded : ∀ offset ∈ items,
      offset.1.natAbs + offset.2.1.natAbs + offset.2.2.natAbs ≤ 110) :
    (LatticeCandidateScan.runtimeOffsetsEnvelope model width modulus items).card ≤
      items.length * (178 + 6 * width) := by
  induction items with
  | nil => simp [LatticeCandidateScan.runtimeOffsetsEnvelope]
  | cons offset tail earlier =>
      have first := runtime_slot_card_le (model := model) width modulus offset
        (bounded offset List.mem_cons_self)
      have tailBound := earlier
        (fun other member => bounded other (List.mem_cons_of_mem _ member))
      simpa only [LatticeCandidateScan.runtimeOffsetsEnvelope, Multiset.card_add,
        List.length_cons, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add first tailBound

private lemma runtime_scan_card_le (N : Nat) :
    (runtimeScanEnvelope (model := model) N).card ≤
      1 + candidateScanWork * (178 + 6 * LatticePairCandidateRecovery.Width N) := by
  have slots := runtime_offsets_card_le (model := model) (LatticePairCandidateRecovery.Width N)
    (modulusBits N) LatticeCandidateScan.offsets.toList
    LatticeRecoveryResources.offset_natAbs_sum_le
  have count : LatticeCandidateScan.offsets.toList.length = candidateScanWork := by
    rw [List.Vector.toList_length]
    exact NumberTheory.nearestPlaneCoefficientBounds3_work
  rw [count] at slots
  simpa only [runtimeScanEnvelope, Multiset.card_add,
    LatticeCandidateSelectorInit.clearAcceptedEventEnvelope, ResourcePool.singleton,
    Multiset.card_replicate] using Nat.add_le_add_left slots 1

private lemma runtime_pair_card_le (N source : Nat) :
    (runtimePairEnvelope (model := model) N source).card ≤
      13 + (nearestPlaneEnvelopeBound (shortLogBits N) (tradeoffBits N) + (shortLogBits N + 3) +
        (9 + 6 * modulusBits N) +
          (1 + candidateScanWork * (178 + 6 * LatticePairCandidateRecovery.Width N)) +
          quadraticGuardedCardBound (LatticePairCandidateRecovery.Width N)) := by
  have scanned := runtime_scan_card_le (model := model) N
  have closed := quadraticGuardedEventEnvelope_card_le (model := model)
    (LatticePairCandidateRecovery.Width N)
  have reset : (LatticePairRecoveryReset.resetEventEnvelope (model := model) N).card = 13 := rfl
  have constants :
      (ResourcePool.ofList (LatticeCandidateConstants.loadTrace (model := model)
        (shortLogBits N) (LatticePairCandidateRecovery.Width N))).card = shortLogBits N + 3 := by
    simp [LatticeCandidateConstants.loadTrace, Word.PowerOfTwo.powerTrace,
      Word.PowerOfTwo.shiftTrace, ResourcePool.ofList]
  simp only [runtimePairEnvelope, runtimePairPrefixEnvelope, Multiset.card_add, reset,
    nearest_card, constants, runtimeSetup_card]
  omega

/-- One setup and native recovery body are paid, including every original offset and pair. -/
def runtimeClassicalCountLimit (modulus m ell coordinateWidth additionalMembers : Nat) : Nat :=
  (9 + 6 * modulus) + 11 + Nat.choose (additionalMembers + 2) 2 *
    (13 + (nearestPlaneEnvelopeBound m ell + (m + 3) + (9 + 6 * modulus) +
      (1 + candidateScanWork * (178 + 6 * coordinateWidth)) +
        quadraticGuardedCardBound coordinateWidth))

lemma runtimeEventEnvelope_card_le (N source additionalMembers : Nat) :
    (runtimeEventEnvelope (model := model) N source additionalMembers).card ≤
      runtimeClassicalCountLimit (modulusBits N) (shortLogBits N) (tradeoffBits N)
        (LatticePairCandidateRecovery.Width N) additionalMembers := by
  have pairs := Nat.mul_le_mul_left (Nat.choose (additionalMembers + 2) 2)
    (runtime_pair_card_le (model := model) N source)
  have setup : (QuadraticScratchInitialization.eventEnvelope (model := model) N).card = 4 := rfl
  have seed : (LatticeEarlyFactorSeed.eventEnvelope (model := model) N).card = 5 := rfl
  have output : (LatticeBatchRecoveryOutput.eventEnvelope (model := model) N).card = 2 := rfl
  simp only [runtimeEventEnvelope, runtimeSharedEnvelope, runtimePairsEnvelope,
    runtimeClassicalCountLimit, ResourcePool.scale, Multiset.card_nsmul,
    Multiset.card_add, runtimeSetup_card, setup, seed, output, LatticePairRecoveryFold.PairCount]
  omega

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
