/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.RSA.ScalarBounds
public import QuantumAlg.Util.RSA.KeyGeneration
import all QuantumAlg.Util.RSA.FixedWidthSampling
import all QuantumAlg.Algorithms.Factoring.RSA.ScalarBounds
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Parameters
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.ClassicalPool.Counts
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.ClassicalPool.MemberCounts
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Space
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.ClassicalCount
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.Space.Scratch
import all
  QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Workspace.Arithmetic

/-! # Same-bit RSA keys, recovery width and complete native classical allowances -/

namespace QuantumAlg.Factoring.RSA.ScalarBounds

open Execution EkeraHastadStyle.Canonical Measured.Runtime
open ClassicalRoutines ClassicalRoutines.NumberTheory.Checked.SignedReduction
open LatticeFixedBatchRecoveryMachine LatticeRecoveryResources

noncomputable section

/-- Signed lattice coordinate width for the original same-bit keys. -/
public def coordinateEnvelope (N : Nat) : Nat :=
  2 ^ 21 * (modulusBits N + tradeoffBits N + shortLogBits N + 1) + 2

/-- The pair workspace, guarded quadratic scratch and retained result of one recovery. -/
public def recoverySpaceEnvelope (N : Nat) : Nat :=
  140 * coordinateEnvelope N + 6 * modulusBits N + 6 * measurementBits N + 91

private lemma pairWidth {b : Nat} (pair : QuantumAlg.RSA.RSAKeyPairBits b)
    (positive : 1 ≤ b) :
    LatticePairCandidateRecovery.Width pair.modulus = coordinateEnvelope pair.modulus := by
  have size := (QuantumAlg.RSA.FixedWidthSampling.modulus_size_eq_two_mul pair positive).trans
    (QuantumAlg.RSA.FixedWidthSampling.modulus_clog_eq_two_mul pair positive).symm
  change 2 * (2 ^ 20 * (Nat.size pair.modulus + tradeoffBits pair.modulus +
    shortLogBits pair.modulus + 1)) + 2 = _
  rw [size, coordinateEnvelope]
  change 2 * (2 ^ 20 * (modulusBits pair.modulus + tradeoffBits pair.modulus +
    shortLogBits pair.modulus + 1)) + 2 = _
  ring

private lemma pairSpace {b : Nat} (pair : QuantumAlg.RSA.RSAKeyPairBits b)
    (positive : 1 ≤ b) :
    LatticeBatchRecoveryWorkspace.allocationBits pair.modulus =
      recoverySpaceEnvelope pair.modulus := by
  rw [LatticeBatchRecoveryWorkspace.allocationBits_eq_structural, recoverySpaceEnvelope,
    ← pairWidth pair positive]
  unfold LatticeBatchRecoveryWorkspace.literalAllocationBits measurementBits
  dsimp only
  change _ = 140 * LatticeWideLllMachine.Width pair.modulus + _ + _ + _
  omega

variable [configuration : Configuration]

/-- The declared-input recovery polynomial, including the original per-slot modulus load. -/
public def recoveryEventEnvelope (N : Nat) : Nat :=
  eventCountBound (modulusBits N) (shortLogBits N) (tradeoffBits N)
    (coordinateEnvelope N) configuration.additionalMembers

/-- The recovery polynomial when all slots share the stored modulus. -/
public def nativeRecoveryEventEnvelope (N : Nat) : Nat :=
  runtimeClassicalCountLimit (modulusBits N) (shortLogBits N) (tradeoffBits N)
    (coordinateEnvelope N) configuration.additionalMembers

/-- The per-batch savings from the stored input apply to setup and each scanned slot. -/
@[expose] public def recoverySaving (N : Nat) : Nat :=
  let q := Nat.clog 2 N
  (6 * q - 1) + membersPerBatch.choose 2 * ((6 * q - 1) + 85 * 69 ^ 2 * (1 + 2 * q))

omit configuration in
private lemma difference (q m ell u extra : Nat) (pos : 0 < q) :
    runtimeClassicalCountLimit q m ell u extra +
      ((6 * q - 1) + (extra + 2).choose 2 * ((6 * q - 1) + 85 * 69 ^ 2 * (1 + 2 * q))) =
    eventCountBound q m ell u extra := by
  unfold runtimeClassicalCountLimit eventCountBound modularSetupCardBound
    candidateScanCardBound candidateSlotCardBound candidateScanWork
  have gap : 12 * q + 8 = 9 + 6 * q + (6 * q - 1) := by omega
  rw [gap]
  ring

/-- Compare the two recovery ceilings at every nontrivial modulus, independent of parity. -/
public lemma recoveryEventEnvelope_eq (N : Nat) (large : 1 < N) :
    nativeRecoveryEventEnvelope N + recoverySaving N = recoveryEventEnvelope N :=
  difference (modulusBits N) (shortLogBits N) (tradeoffBits N) (coordinateEnvelope N)
    configuration.additionalMembers (Nat.clog_pos Nat.one_lt_two large)

/-- One paid member includes both sampled streams, setup, packing and reloading. -/
@[expose] public def memberOperationEnvelope (N : Nat) : Nat :=
  let w := Nat.clog 2 (N + 1)
  let m := Nat.clog 2 N / 2 + 1
  let ell := (m + 1) / 2
  let step := 1 + (30 * w + 72 + (2 * w * (2 * w + 13) + 5))
  (m + 2 * ell) * step + ((ell + m).choose 2 + ell.choose 2) * 3 + (30 * w + 74) + 3

/-- The two exponent streams, draw, setup, recovery, selection and seed are all charged. -/
public def classicalOperationEnvelope (N count : Nat) : Nat :=
  let member := memberOperationEnvelope N
  2 + (count * ((42 * modulusBits N + 162) + ((8 + 6 * (arithmeticBits N + 1)) +
    (membersPerBatch * member + nativeRecoveryEventEnvelope N))) + (3 * count + 1))

/-- The four operand cells stay live while the sequential scratch spaces share a peak. -/
public def classicalSpaceEnvelope (N count : Nat) : Nat :=
  let w := arithmeticBits N
  let q := modulusBits N
  let scratch := RSA2048.Measured.Runtime.scalarScratch q w
    (RSA2048.Measured.Runtime.roundScratchBits w (signedWidth w))
    (recoverySpaceEnvelope N + (8 * q + 2))
  literalLiveBits N count + scratch

omit configuration in
private lemma positiveMember (m ell w : Nat) (wide : 5 ≤ w) :
    (ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.roundClassicalBudget
      m ell w).card ≤ memberClassicalCountLimit m ell w := by
  cases w with
  | zero => omega
  | succ prior => exact member_classical_card_le m ell prior

/-- The actual independent ledger fits the same-bit scalar sum for all positive batch counts. -/
public lemma sameBit_classicalOperationEnvelope_le {bitWidth : Nat}
    (pair : QuantumAlg.RSA.RSAKeyPairBits bitWidth) (positive : 1 ≤ bitWidth)
    (laterCount : Nat) :
    classicalOperationBoundAtCount pair.modulus (laterCount + 1) ≤
      classicalOperationEnvelope pair.modulus (laterCount + 1) := by
  let N := pair.modulus
  have member := positiveMember (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
    (Measured.measuredRSA_orderedKey_arithmeticWidth pair)
  have recover := runtimeEventEnvelope_card_le (model := Model) pair.modulus
    (arithmeticBits N + 1) configuration.additionalMembers
  rw [pairWidth pair positive] at recover
  have inner := Nat.add_le_add (Nat.mul_le_mul_left membersPerBatch member) recover
  rw [classicalOperationBoundAtCount, runClassicalBudget_card_succ,
    Source.drawEnvelope_card, RSA2048.Measured.Runtime.setup_card]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left (laterCount + 1)
    (Nat.add_le_add_left (Nat.add_le_add_left inner _) _)) _) 2

omit configuration in
private lemma compareOperationTotals (paid old added saved count : Nat)
    (covered : count * added + 2 ≤ count * saved)
    (balance : paid + 3 + saved = old + added) :
    2 + (count * paid + (3 * count + 1)) ≤ count * old + 1 := by
  have repeated := congrArg (count * ·) balance
  simp only [Nat.mul_add, Nat.mul_comm count 3] at repeated
  omega

/-- The declared classical allowance still applies when the cheaper recovery covers all
additional native work. The comparison uses only public widths and the configured count. -/
public lemma sameBit_declaredOperationEnvelope_le {b : Nat}
    (pair : QuantumAlg.RSA.RSAKeyPairBits b) (positive : 1 ≤ b) (later : Nat)
    (covered : (later + 1) * (membersPerBatch * memberOperationEnvelope pair.modulus +
        6 * Nat.clog 2 (pair.modulus + 1) + 13) + 2 ≤
      (later + 1) * (membersPerBatch + 2 * Nat.clog 2 pair.modulus + recoverySaving pair.modulus)) :
    classicalOperationBoundAtCount pair.modulus (later + 1) ≤
      (later + 1) * (44 * Nat.clog 2 pair.modulus + 166 + membersPerBatch +
        recoveryEventEnvelope pair.modulus) + 1 := by
  have large : 1 < pair.modulus := by
    have width := modulusBits_sameBit pair positive
    have nonzero : 0 < modulusBits pair.modulus := by omega
    exact (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp nonzero
  refine (sameBit_classicalOperationEnvelope_le pair positive later).trans ?_
  rw [← recoveryEventEnvelope_eq pair.modulus large]
  unfold classicalOperationEnvelope
  dsimp only
  refine compareOperationTotals _ _ _ _ _ covered ?_
  change (42 * Nat.clog 2 pair.modulus + 162) +
    ((8 + 6 * (Nat.clog 2 (pair.modulus + 1) + 1)) + _) + 3 + _ = _
  omega

/-- Both space roles use the same additional allowance beyond the actual caller. -/
public lemma sameBit_classicalSpaceEnvelope_eq {bitWidth : Nat}
    (pair : QuantumAlg.RSA.RSAKeyPairBits bitWidth) (positive : 1 ≤ bitWidth)
    (laterCount : Nat) :
    classicalBitBoundAtCount pair.modulus (laterCount + 1) =
      classicalSpaceEnvelope pair.modulus (laterCount + 1) := by
  let N := pair.modulus
  let w := arithmeticBits N
  let q := modulusBits N
  let round := RSA2048.Measured.Runtime.roundScratchBits w (signedWidth w)
  let total := fun allocation : Nat =>
    literalLiveBits N (laterCount + 1) +
      RSA2048.Measured.Runtime.scalarScratch q w round (allocation + (8 * q + 2))
  exact (added_classical_projection N (laterCount + 1)).trans
    (congrArg total (pairSpace pair positive))

end

end QuantumAlg.Factoring.RSA.ScalarBounds
