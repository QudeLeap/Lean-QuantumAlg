/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.ClassicalPool.Counts
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.ClassicalPool.MemberCounts
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Classical.Count
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Instances.Native.RSA2048.Parameters

/-! # Literal scalar ceiling of the actual paid four-batch RSA-2048 classical ledger -/

namespace QuantumAlg.Factoring.RSA2048.Measured.Runtime

open Execution EkeraHastadStyle.Canonical ClassicalRoutines
open RSA.Measured.Runtime
open LatticeFixedBatchRecoveryMachine LatticeRecoveryResources

noncomputable section

attribute [local instance] RSA.Configuration.rsa2048

private lemma setup_card (N : Nat) :
    (RSA.Measured.Trial.setupEnvelope N).card = 8 + 6 * (arithmeticBits N + 1) := by
  rw [RSA.Measured.Trial.setupEnvelope, Multiset.card_add, nativePower_card]
  change 4 + (4 + 6 * (arithmeticBits N + 1)) = _
  omega

/-- The paid runtime operations include both original streams and every original recovery slot. -/
def classicalOperationLimit : Nat := 13_881_801_469_207_772_607

private def fixedOperationSum (member recovery : Nat) : Nat :=
  2 + 4 * ((42 * 2048 + 162) + ((8 + 6 * 2049) + (20 * member + recovery))) + 13

private lemma fixedOperationSum_mono {member recovery memberBudget recoveryBudget : Nat}
    (memberBound : member ≤ memberBudget) (recoveryBound : recovery ≤ recoveryBudget) :
    fixedOperationSum member recovery ≤ fixedOperationSum memberBudget recoveryBudget := by
  unfold fixedOperationSum
  have active := Nat.add_le_add (Nat.mul_le_mul_left 20 memberBound) recoveryBound
  have opened := Nat.add_le_add_left (Nat.add_le_add_left active (8 + 6 * 2049)) (42 * 2048 + 162)
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 opened) 2) 13

private lemma fixed_budget_value :
    fixedOperationSum (memberClassicalCountLimit 1025 513 2048)
      (runtimeClassicalCountLimit 2048 1025 513 7_522_484_226 18) = classicalOperationLimit := by
  norm_num [fixedOperationSum, memberClassicalCountLimit, preparedCap, runtimeClassicalCountLimit,
    nearestPlaneEnvelopeBound, RSA.shortLogRecoveryFuel, candidateScanWork,
    quadraticGuardedCardBound, natSqrtCardBound, QuadraticPrefix.discriminantWidth,
    QuadraticPrefix.centerWidth, classicalOperationLimit, Nat.choose_two_right]

private def memberCard (m ell w : Nat) : Nat :=
  (ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.roundClassicalBudget m ell w).card

private def recoveryCard (N source : Nat) : Nat :=
  (runtimeEventEnvelope (model := Model) N source 18).card

private lemma rebind_member_card {m ell width m' ell' width' : Nat}
    (short : m = m') (tradeoff : ell = ell') (arithmetic : width = width') :
    memberCard m ell width = memberCard m' ell' width' := by
  subst m'
  subst ell'
  subst width'
  rfl

private lemma rebind_fixed_count
    {seed draw setup sampleCount member recovery member' recovery' : Nat}
    (seedCard : seed = 2) (drawCard : draw = 42 * 2048 + 162)
    (setupCard : setup = 8 + 6 * 2049) (members : sampleCount = 20)
    (memberEq : member = member') (recoveryEq : recovery = recovery') :
    seed + ((3 + 1) * (draw + (setup + (sampleCount * member + recovery))) +
      (3 * (3 + 1) + 1)) = fixedOperationSum member' recovery' := by
  rw [seedCard, drawCard, setupCard, members, memberEq, recoveryEq]
  all_goals rfl

private lemma fixed_count_ledger {N : Nat} (fixed : NativeRSA2048.FixedWidthModel N) :
    (runClassicalBudget N 4).card = fixedOperationSum (memberCard 1025 513 2048)
      (recoveryCard N 2049) := by
  have arithmetic : arithmeticBits N = 2048 := NativeRSA2048.model_arithmeticBits_eq fixed
  have modulus : modulusBits N = 2048 := NativeRSA2048.model_modulusBits_eq fixed
  have short : shortLogBits N = 1025 := NativeRSA2048.model_shortLogBits_eq fixed
  have tradeoff : tradeoffBits N = 513 := NativeRSA2048.model_tradeoffBits_eq fixed
  have width : arithmeticBits N + 1 = 2049 := congrArg (fun w : Nat => w + 1) arithmetic
  have drawCard : (Source.drawEnvelope N).card = 42 * 2048 + 162 := by
    calc
      _ = 42 * modulusBits N + 162 := Source.drawEnvelope_card N
      _ = _ := congrArg (fun bits : Nat => 42 * bits + 162) modulus
  have seedCard : (ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.seedClassicalTrace
      (arithmeticBits N)).length = 2 := rfl
  have members : RSA.membersPerBatch = 20 := rfl
  have finalSetup := (setup_card N).trans (congrArg (fun w : Nat => 8 + 6 * w) width)
  have memberEq := rebind_member_card short tradeoff arithmetic
  have recoveryEq := congrArg (recoveryCard N) width
  exact (runClassicalBudget_card_succ N 3).trans
    (rebind_fixed_count seedCard drawCard finalSetup members memberEq recoveryEq)

private lemma fixed_recovery_card_le {N : Nat} (fixed : NativeRSA2048.FixedWidthModel N) :
    recoveryCard N 2049 ≤ runtimeClassicalCountLimit 2048 1025 513 7_522_484_226 18 := by
  have coordinate : LatticePairCandidateRecovery.Width N = 7_522_484_226 :=
    NativeRSA2048.model_coordinateWidth_eq fixed
  have bound := runtimeEventEnvelope_card_le (model := Model) N 2049 18
  rw [NativeRSA2048.model_modulusBits_eq fixed, NativeRSA2048.model_shortLogBits_eq fixed,
    NativeRSA2048.model_tradeoffBits_eq fixed, coordinate] at bound
  exact bound

/-- The actual independent coordinate ledger fits the fixed width-specific classical count. -/
lemma runClassicalBudget_card_le {N : Nat} (fixed : NativeRSA2048.FixedWidthModel N) :
    (runClassicalBudget N 4).card ≤ classicalOperationLimit :=
  (fixed_count_ledger fixed).trans_le
    ((fixedOperationSum_mono (member_classical_card_le 1025 513 2047)
      (fixed_recovery_card_le fixed)).trans_eq fixed_budget_value)

end

end QuantumAlg.Factoring.RSA2048.Measured.Runtime
