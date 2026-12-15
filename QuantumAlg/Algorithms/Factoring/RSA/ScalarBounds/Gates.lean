/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.RSA.ScalarBounds
import all QuantumAlg.Algorithms.Factoring.RSA.ScalarBounds
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.GateBudget
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Time
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source

/-!
# Gate and duration envelopes of the stored-modulus RSA program

Count both multiplication rows before adding the exchange. The row subtraction
is a natural subtraction, so multiplying out the usual polynomial requires
care when the arithmetic word has width one.
-/

namespace QuantumAlg.Factoring.RSA.ScalarBounds

open Execution EkeraHastadStyle.Canonical Measured.Runtime

noncomputable section

/-- Feedback rotations on the two chronological exponent streams. -/
public def feedbackEnvelope (N : Nat) : Nat :=
  (tradeoffBits N + shortLogBits N).choose 2 + (tradeoffBits N).choose 2

/-- The single control, two words and three helpers shared by all positive batches. -/
public def qubitEnvelope (N : Nat) : Nat := 2 * arithmeticBits N + 4

variable [configuration : Configuration]

/-- Two row scans and one controlled exchange per measured bit. -/
public def toffoliEnvelope (N count : Nat) : Nat :=
  let w := arithmeticBits N
  let rows := measurementBits N * (2 * w)
  membersPerBatch * count * (rows * (14 * w - 23) + measurementBits N * w)

/-- The same row scans and exchange charged at the CNOT coordinate. -/
public def cnotEnvelope (N count : Nat) : Nat :=
  let w := arithmeticBits N
  let rows := measurementBits N * (2 * w)
  membersPerBatch * count * (rows * (54 * w - 90) + measurementBits N * (2 * w))

/-- Preparation, arithmetic, feedback, full reset and reseeding on the same recycled bank. -/
public def singleQubitEnvelope (N count : Nat) : Nat :=
  let w := arithmeticBits N
  let rows := measurementBits N * (2 * w)
  1 + membersPerBatch * count *
    (rows * (12 * w - 16) + (3 * measurementBits N + feedbackEnvelope N + qubitEnvelope N) + 1)

/-- A scalar upper bound for the chronological quantum duration. -/
public def quantumTimeEnvelope (N count : Nat) : Nat :=
  toffoliEnvelope N count + cnotEnvelope N count + singleQubitEnvelope N count

open RSA2048.Measured.Runtime in
omit configuration in
private lemma namedGate (t c h m p : Nat) (g : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := RSA.Measured.Runtime.Model) (.gate g)
      (ResourcePool.ofCounts (namedCoordinates t c h m p)) =
      match g with
      | .toffoli => t
      | .cnot => c
      | .singleQubit => h := by
  cases g <;> simp [namedCoordinates, toffoliEvent, cnotEvent, singleQubitEvent,
    measurementEvent, preparationEvent, ResourcePool.ofCounts]

open RSA2048.Measured.Runtime in
private lemma measuredGate (N later : Nat) (g : AlgorithmGate.Coordinate) :
    gateCountBoundAtCount N (later + 1) g =
      match g with
      | .toffoli => toffoliEnvelope N (later + 1)
      | .cnot => cnotEnvelope N (later + 1)
      | .singleQubit => singleQubitEnvelope N (later + 1) := by
  rw [gateCountBoundAtCount, ite_eq_right (Nat.succ_ne_zero later),
    positiveQuantumBudget_eq_literal]
  dsimp only [literalPositiveQuantumBudget, quantumCoordinates]
  rw [namedGate]
  cases g with
  | toffoli => rfl
  | cnot => rfl
  | singleQubit =>
      unfold singleQubitEnvelope
      dsimp only
      rw [Nat.add_comm 1]
      rfl

/-- Exact Toffoli allowance in the independent positive-count budget. -/
public lemma toffoliEnvelope_eq (N laterCount : Nat) :
    gateCountBoundAtCount N (laterCount + 1) .toffoli = toffoliEnvelope N (laterCount + 1) :=
  measuredGate N laterCount .toffoli

/-- Exact CNOT allowance in the independent positive-count budget. -/
public lemma cnotEnvelope_eq (N laterCount : Nat) :
    gateCountBoundAtCount N (laterCount + 1) .cnot = cnotEnvelope N (laterCount + 1) :=
  measuredGate N laterCount .cnot

/-- The peripheral allowance includes the complete initial and repeated seed loads. -/
public lemma singleQubitEnvelope_le (N laterCount : Nat) :
    gateCountBoundAtCount N (laterCount + 1) .singleQubit ≤
      singleQubitEnvelope N (laterCount + 1) :=
  (measuredGate N laterCount .singleQubit).le

omit configuration in
private lemma streamDuration (w first ell members count : Nat) :
    let measured := first + ell
    let rows := measured * (2 * w)
    let rounds := members * count
    let feedback := first.choose 2 + ell.choose 2
    1 + count * (members * (literalStreamTime w first + literalStreamTime w ell + 2)) ≤
      rounds * (rows * (14 * w - 23) + measured * w) +
      rounds * (rows * (54 * w - 90) + measured * (2 * w)) +
      (1 + rounds * (rows * (12 * w - 16) + (3 * measured + feedback + (2 * w + 4)) + 1)) := by
  dsimp only [literalStreamTime]
  exact (Nat.le_add_right _ (members * count * (2 * w + 3))).trans_eq (by ring)

/-- Both measured streams obey the sum of the independent native gate allowances. -/
public lemma quantumTimeEnvelope_le (N laterCount : Nat) :
    quantumTimeBoundAtCount N (laterCount + 1) ≤ quantumTimeEnvelope N (laterCount + 1) := by
  unfold quantumTimeBoundAtCount literalQuantumTime
  dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero laterCount)]
  exact streamDuration (arithmeticBits N) (tradeoffBits N + shortLogBits N)
    (tradeoffBits N) membersPerBatch (laterCount + 1)

omit configuration in
private lemma rowPolynomial (w : Nat) (different : w ≠ 1) :
    2 * w * (14 * w - 23) + w = 28 * w ^ 2 - 45 * w ∧
    2 * w * (54 * w - 90) + 2 * w = 108 * w ^ 2 - 178 * w := by
  by_cases empty : w = 0
  · subst w
    decide
  constructor
  · calc
      _ = w * (2 * (14 * w - 23) + 1) := by ring
      _ = w * (28 * w - 45) := congrArg (w * ·) (by omega)
      _ = _ := by rw [Nat.mul_sub]; ring_nf
  · calc
      _ = w * (2 * (54 * w - 90) + 2) := by ring
      _ = w * (108 * w - 178) := congrArg (w * ·) (by omega)
      _ = _ := by rw [Nat.mul_sub]; ring_nf

/-- The original expanded formulas hold throughout the executable domain, including even
moduli. They also agree at zero, where the independent word width is zero. -/
public lemma gate_polynomials (N count : Nat) (different : N ≠ 1) :
    let w := Nat.clog 2 (N + 1)
    let m := Nat.clog 2 N / 2 + 1
    let ell := (m + 1) / 2
    let total := membersPerBatch * count * (ell + m + ell)
    toffoliEnvelope N count = total * (28 * w ^ 2 - 45 * w) ∧
    cnotEnvelope N count = total * (108 * w ^ 2 - 178 * w) := by
  have width : arithmeticBits N ≠ 1 := by
    intro one
    have cap := modulus_lt_arithmeticCapacity N
    rw [one] at cap
    have zero : N = 0 := by omega
    subst N
    exact absurd one (by decide)
  obtain ⟨toffoli, cnot⟩ := rowPolynomial (arithmeticBits N) width
  change toffoliEnvelope N count = membersPerBatch * count * measurementBits N *
    (28 * arithmeticBits N ^ 2 - 45 * arithmeticBits N) ∧
    cnotEnvelope N count = membersPerBatch * count * measurementBits N *
    (108 * arithmeticBits N ^ 2 - 178 * arithmeticBits N)
  rw [← toffoli, ← cnot, toffoliEnvelope, cnotEnvelope]
  constructor <;> ring

/-- The original peripheral polynomial is valid even at the one-bit boundary. -/
public lemma singleQubit_polynomial (N count : Nat) :
    let w := Nat.clog 2 (N + 1)
    let m := Nat.clog 2 N / 2 + 1
    let ell := (m + 1) / 2
    singleQubitEnvelope N count = 1 + membersPerBatch * count *
      ((ell + m + ell) * (24 * w ^ 2 - 32 * w + 3) + feedbackEnvelope N + qubitEnvelope N + 1) := by
  let w := arithmeticBits N
  have row : 2 * w * (12 * w - 16) = 24 * w ^ 2 - 32 * w := by
    rw [Nat.mul_sub]
    ring_nf
  change singleQubitEnvelope N count = 1 + membersPerBatch * count *
    (measurementBits N * (24 * w ^ 2 - 32 * w + 3) + feedbackEnvelope N + qubitEnvelope N + 1)
  rw [← row, singleQubitEnvelope]
  dsimp only [w]
  ring

end

end QuantumAlg.Factoring.RSA.ScalarBounds
