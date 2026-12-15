/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.SpaceCoordinates
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Workspace.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Pair.Workspace.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Quadratic.Workspace.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Quadratic.Candidates.Prefix.Layout
import all QuantumAlg.Components.Classical.NumberTheory.Nat.Sqrt.Layout
import all QuantumAlg.Util.RSA.ShortLog.Widths
import all QuantumAlg.Util.RSA.FixedWidthSampling
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source

/-! # The exact one-bank space in public size arithmetic -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

/-- The simultaneous classically allocated cells of every pair and the terminal package. -/
def allocationWidth (q first ell wide : Nat) : Nat :=
  let measured := first + ell
  let center := wide + 1
  let discriminant := center + center
  let factor := center + 1
  let pair := 104 * wide + 5 * q + 4 * measured + 2 * first + 2 * ell + 33
  let quadratic := 5 * discriminant + 7 * factor + center + 8 * discriminant + 10
  2 * factor + q + 3 + pair + quadratic

private lemma coordinateWidth_eq (N m ell : Nat) :
    RSA.ShortLogWidths.coordinateWidth N m ell =
      2 * (2 ^ 20 * (Nat.size N + ell + m + 1)) + 2 := by
  unfold RSA.ShortLogWidths.coordinateWidth RSA.ShortLogWidths.operandWidthBound
    RSA.ShortLogWidths.inputBitWidth RSA.shortLogRecoveryInputBits
  rfl

private lemma recoveryAllocation_structural (N : Nat) :
    LatticeBatchRecoveryWorkspace.allocationBits N =
      allocationWidth (modulusBits N) (tradeoffBits N + shortLogBits N) (tradeoffBits N)
        (LatticeWideLllMachine.Width N) := by
  simp only [LatticeBatchRecoveryWorkspace.allocationBits,
    LatticePairRecoveryWorkspace.allocationBits, QuadraticScratchLayout.allocationBits,
    allocationWidth, ClassicalRoutines.NumberTheory.NatSqrt.workWidth,
    QuadraticPrefix.discriminantWidth, QuadraticPrefix.centerWidth]
  rfl

private lemma recoveryAllocation_eq (N : Nat) :
    let q : Nat := Nat.clog 2 N
    let m : Nat := q / 2 + 1
    let ell : Nat := (m + 1) / 2
    let wide : Nat := 2 * (2 ^ 20 * (Nat.size N + ell + m + 1)) + 2
    LatticeBatchRecoveryWorkspace.allocationBits N = allocationWidth q (ell + m) ell wide := by
  rw [recoveryAllocation_structural]
  change allocationWidth _ _ _ (RSA.ShortLogWidths.coordinateWidth N (shortLogBits N)
    (tradeoffBits N)) = _
  rw [coordinateWidth_eq]
  rfl

/-- Keep the actual shared-bank and peak recovery alternatives at every batch count. -/
def classicalSyntax (q measured recovery count : Nat) : Nat :=
  if count = 0 then q + 1
  else 21 * q + 18 * measured + 4 + max (9 * q + 14) (recovery + 7 * q + 1)

private lemma classicalBitBound_structural (N count : Nat) :
    Retry.Finite.Cleanup.classicalBitBound N count =
      classicalSyntax (modulusBits N) (measurementBits N)
        (LatticeBatchRecoveryWorkspace.allocationBits N) count := by
  cases count with
  | zero => rfl
  | succ count => simp only [Retry.Finite.Cleanup.classicalBitBound, classicalSyntax,
      Nat.succ_ne_zero, ite_false]

/-- Expand the actual bit budget, including every simultaneous recovery cell. -/
lemma classicalBitBound_eq_arithmetic (N count : Nat) :
    let q : Nat := Nat.clog 2 N
    let m : Nat := q / 2 + 1
    let ell : Nat := (m + 1) / 2
    let first : Nat := ell + m
    let measured : Nat := first + ell
    let wide : Nat := 2 * (2 ^ 20 * (Nat.size N + ell + m + 1)) + 2
    Retry.Finite.Cleanup.classicalBitBound N count =
      classicalSyntax q measured (allocationWidth q first ell wide) count := by
  rw [classicalBitBound_structural, recoveryAllocation_eq]
  rfl

private lemma sameBit_allocation (n count : Nat) :
    let q := 2 * n
    let m := q / 2 + 1
    let ell := (m + 1) / 2
    let first := ell + m
    let wide := 2 * (2 ^ 20 * (q + ell + m + 1)) + 2
    classicalSyntax q (first + ell) (allocationWidth q first ell wide) count + (q + 1) =
      if count = 0 then 4 * n + 2
      else 880803934 * n + 293601328 * ((n + 2) / 2) + 587202961 := by
  dsimp only [classicalSyntax, allocationWidth]
  split <;> omega

/-- The borrowed input replaces the recovery copy at the positive-count peak.
The zero-count branch retains just the output and the borrowed input. -/
lemma classicalBitBound_with_input_sameBit {n : Nat} (pair : RSA.RSAKeyPairBits n)
    (positive : 1 ≤ n) (count : Nat) :
    Retry.Finite.Cleanup.classicalBitBound pair.modulus count +
        (Nat.clog 2 (pair.modulus + 1) + 1) =
      if count = 0 then 4 * n + 2
      else 880803934 * n + 293601328 * ((n + 2) / 2) + 587202961 := by
  have input := arithmeticBits_sameBit pair positive
  unfold arithmeticBits at input
  rw [classicalBitBound_eq_arithmetic, RSA.FixedWidthSampling.modulus_clog_eq_two_mul pair positive,
    RSA.FixedWidthSampling.modulus_size_eq_two_mul pair positive, input]
  exact sameBit_allocation n count

/-- Only a positive batch count retains the physical Fourier and workspace bank. -/
lemma qubitBound_eq_arithmetic (N count : Nat) :
    let q : Nat := Nat.clog 2 N
    let m : Nat := q / 2 + 1
    let ell : Nat := (m + 1) / 2
    Retry.Finite.Cleanup.qubitBound N count =
      if count = 0 then 0 else (ell + m) + ell + q := by
  cases count <;> rfl

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
