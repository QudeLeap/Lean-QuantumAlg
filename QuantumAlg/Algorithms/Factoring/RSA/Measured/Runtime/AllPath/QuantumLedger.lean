/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.AllPath
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Pool
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Pool.Opening
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.ResourceBounds
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Ledger
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.Ledger
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Events
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Counts
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Resources
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Resources
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Clean.Resources
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.MAC.Resources
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Resources.Pool

/-! # Supported native gate bounds fit the independent syntactic allowance -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime
open MAU.Multiplication.Gidney.Measured.Runtime

private lemma oddRowPool_card_le (width : Nat) :
    (MAC.oddRowPool (oracles := .empty) (services := .empty) width).card ≤ 82 * width := by
  simp only [MAC.oddRowPool, MAU.Addition.Gidney.Measured.Instruction.coordinatePool,
    ResourcePool.singleton, Multiset.card_replicate, Multiset.card_add]
  omega

private lemma oddCleanPool_card_le (width : Nat) :
    (Clean.oddPool (oracles := .empty) (services := .empty) width).card ≤
      2 * width * (82 * width) + 3 * width := by
  simp only [Clean.oddPool, ResourcePool.scale,
    MAU.Addition.Gidney.Measured.Instruction.coordinatePool, ResourcePool.singleton,
    Multiset.card_replicate, Multiset.card_add, Multiset.card_nsmul, Nat.add_zero]
  have part := Nat.mul_le_mul_left width (oddRowPool_card_le width)
  calc
    _ ≤ width * (82 * width) + (width + 2 * width + width * (82 * width)) := by
      omega
    _ = _ := by ring

private lemma oddStage_card_le (width bits position : Nat) :
    ((QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Resources.oneQubit : ResourcePool Model) +
      (Clean.oddPool (oracles := .empty) (services := .empty) width +
        Stage.tailPool position)).card ≤ Stream.stageCountBound width bits position := by
  simp only [Stage.tailPool, QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Resources.oneQubit,
    QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Resources.oneMeasurement,
    ResourcePool.singleton, Multiset.card_replicate, Multiset.card_add, Multiset.card_nsmul,
    Nat.mul_one]
  have clean := oddCleanPool_card_le width
  have arithmetic : 2 * width * (82 * width) ≤ 2 * width * (90 * width + 14) :=
    Nat.mul_le_mul_left _ (by omega)
  have paid : 0 ≤ (if width = 0 then 0 else
      5 + (30 * width + 72) + (1 + 3 * (bits - (position + 1)))) := Nat.zero_le _
  simp only [Stream.stageCountBound]
  omega

private lemma oddSuffix_card_le (width bits remaining position : Nat) :
    (Stream.suffixOddPool width remaining position).card ≤
      Stream.sumBound (Stream.stageCountBound width bits) remaining position := by
  induction remaining generalizing position with
  | zero =>
      simp [Stream.suffixOddPool, Stream.sumBound,
        QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Resources.feedbackWork]
  | succ remaining ih =>
      rw [← Stream.suffixOddPool_succ, Multiset.card_add]
      change _ ≤ Stream.stageCountBound width bits position +
        Stream.sumBound (Stream.stageCountBound width bits) remaining (position + 1)
      exact Nat.add_le_add (oddStage_card_le width bits position) (ih (position + 1))

private lemma oddMember_card_le (m ell width : Nat) :
    (Member.programOddQuantumPool m ell width).card ≤
      Member.programEventCountBound m ell width := by
  let first := Stream.suffixOddPool width (ell + m) 0
  let last := Stream.suffixOddPool width ell 0
  let firstBound := Stream.sumBound (Stream.stageCountBound width (ell + m)) (ell + m) 0
  let lastBound := Stream.sumBound (Stream.stageCountBound width ell) ell 0
  have firstLe : first.card ≤ firstBound := oddSuffix_card_le width (ell + m) (ell + m) 0
  have lastLe : last.card ≤ lastBound := oddSuffix_card_le width ell ell 0
  have overhead : lastBound ≤ 30 * width + 74 + lastBound := by omega
  change (first + last).card ≤ firstBound + (30 * width + 74 + lastBound)
  exact (Multiset.card_add first last).trans_le
    (Nat.add_le_add firstLe (lastLe.trans overhead))

private lemma oddRound_card_le (N : Nat) :
    (Member.Trial.roundOddQuantumPool (shortLogBits N) (tradeoffBits N) (arithmeticBits N)).card ≤
      roundEventCountBound N := by
  unfold Member.Trial.roundOddQuantumPool roundEventCountBound
  have accepted := oddMember_card_le (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
  have reset :=
    Multiset.card_le_card (Multiset.filter_le (fun event : Resource.Event Model =>
      Member.Trial.keepQuantum event = true) (BankReset.eventBudget (arithmeticBits N)))
  have seed :=
    Multiset.card_le_card (Multiset.filter_le (fun event : Resource.Event Model =>
      Member.Trial.keepQuantum event = true) (Preparation.seedEventBudget (arithmeticBits N)))
  change (Member.Trial.quantumPart (BankReset.eventBudget _)).card ≤ _ at reset
  change (Member.Trial.quantumPart (Preparation.seedEventBudget _)).card ≤ _ at seed
  have resetCard : (BankReset.eventBudget (arithmeticBits N)).card =
      2 * (2 * arithmeticBits N + 4) := by
    simp only [BankReset.eventBudget, Multiset.card_add, Multiset.card_nsmul,
      ResourcePool.singleton, Multiset.card_replicate, Nat.mul_one, Nat.two_mul]
  have seedCard : (Preparation.seedEventBudget (arithmeticBits N)).card = 3 := by
    simp only [Preparation.seedEventBudget, Preparation.seedClassicalTrace, Multiset.card_add,
      ResourcePool.ofList_cons, ResourcePool.ofList_nil, ResourcePool.singleton,
      Multiset.card_replicate, Multiset.card_zero]
  rw [resetCard] at reset
  rw [seedCard] at seed
  simp only [Multiset.card_add]
  omega

/-- The independent supported ledger fits the larger syntactic gate allowance. -/
lemma positiveQuantumBudget_gateCount_le_allPath [Configuration] (N count : Nat)
    (gate : AlgorithmGate.Coordinate) :
    ResourcePool.count (.gate gate : Resource.Event Model) (positiveQuantumBudget N count) ≤
      positiveAllPathGateBound N count gate := by
  simp only [positiveQuantumBudget, positiveAllPathGateBound, membersOddQuantumPool,
    ResourcePool.count_add, ResourcePool.count_nsmul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left count
    (Nat.mul_le_mul_left membersPerBatch
      ((Multiset.count_le_card _ _).trans (oddRound_card_le N)))) _

end QuantumAlg.Factoring.RSA.Measured.Runtime
