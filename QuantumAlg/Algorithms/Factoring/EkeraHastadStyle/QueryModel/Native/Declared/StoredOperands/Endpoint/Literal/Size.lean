/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Size
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Observation.Size
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Size
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Complete
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Scan
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Scope
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Slot
import all QuantumAlg.Primitives.QFT.Source.Size

/-! # The actual stored syntax allowance in public size arithmetic -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open LatticeFixedBatchRecoveryMachine

private lemma recoveryWorkspaceCount_closed (N : Nat) :
    recoveryWorkspaceCount N = 166 := by
  simp only [recoveryWorkspaceCount, topSlots, sharedSlots, candidateSlots, stateSlots, targetSlots,
    lllSlots, planeSlots, quadraticSlots, LatticeCandidateSlotWorkspaceLayout.shapes_length]
  rfl

private lemma runtimeScanSizeLimit_eq_arithmetic (width : Nat) :
    runtimeScanSizeLimit width = 3 + (85 * 69 ^ 2) * (18 * width + 12 + 119 + 1) := by
  have offsets := LatticeCandidateScan.offsets.toList_length.trans
    NumberTheory.nearestPlaneCoefficientBounds3_work
  simp only [runtimeScanSizeLimit, offsets, runtimeSlotSizeLimit,
    ClassicalRoutines.Modular.NativePower.Runtime.codeSize]

/-- The original bounded pair enumeration and allocation. -/
def recoverySyntax (q measured wide : Nat) : Nat :=
  let power := 18 * q + 12
  let scan := 3 + (85 * 69 ^ 2) * (18 * wide + 12 + 119 + 1)
  let pair := 12 * measured + 1022 + power + scan
  166 + (35 + power + (1 + Nat.choose 16 2 * (pair + 1)))

/-- Two complete stored inverse Fourier trees and the original paid setup. -/
def observationSyntax (arithmetic first ell : Nat) : Nat :=
  let measured := first + ell
  let firstQft := 22 * (first * first + 4 * first + 2 * (first / 2) + 4)
  let secondQft := 22 * (ell * ell + 4 * ell + 2 * (ell / 2) + 4)
  18 * (arithmetic + 1) + 40 + 4 * measured + firstQft + secondQft

private lemma runtimeRecoverySizeLimit_eq_arithmetic (N : Nat) :
    let q : Nat := Nat.clog 2 N
    let m : Nat := q / 2 + 1
    let ell : Nat := (m + 1) / 2
    let wide : Nat := 2 * (2 ^ 20 * (Nat.size N + ell + m + 1)) + 2
    runtimeRecoverySizeLimit N 14 = recoverySyntax q ((ell + m) + ell) wide := by
  simp only [runtimeRecoverySizeLimit, recoveryWorkspaceCount_closed, runtimeRecoveryBodySizeLimit,
    pairFoldSizeLimit, runtimePairSizeLimit, runtimeScanSizeLimit_eq_arithmetic, recoverySyntax]
  rfl

private lemma observationSizeLimit_eq_arithmetic (N : Nat) :
    let q : Nat := Nat.clog 2 N
    let m : Nat := q / 2 + 1
    let ell : Nat := (m + 1) / 2
    observationSizeLimit N = observationSyntax (Nat.clog 2 (N + 1)) (ell + m) ell := rfl

private lemma initialBatchSizeLimit_literal (N : Nat) :
    initialBatchSizeLimit N =
      (96 * modulusBits N + 390) + 2 * measurementBits N + 52 + observationSizeLimit N +
        15 * (resetSizeLimit N + observationSizeLimit N + 4) + runtimeRecoverySizeLimit N 14 := rfl

private lemma reusedBatchSizeLimit_literal (N : Nat) :
    reusedBatchSizeLimit N =
      (96 * modulusBits N + 390) + 3 +
        16 * (resetSizeLimit N + observationSizeLimit N + 4) + runtimeRecoverySizeLimit N 14 := rfl

private lemma resetSizeLimit_literal (N : Nat) :
    let q : Nat := Nat.clog 2 N
    let m : Nat := q / 2 + 1
    let ell : Nat := (m + 1) / 2
    resetSizeLimit N = 9 * ((ell + m) + ell + q) + 5 := rfl

/-- Count the original initial bank, later banks, and one reset after each batch. -/
def completedSyntax (count draw measured observe reset recover : Nat) : Nat :=
  let reuse := reset + observe + 4
  let initial := draw + 2 * measured + 52 + observe + 15 * reuse + recover
  let later := draw + 3 + 16 * reuse + recover
  if count = 0 then 1 else 21 + initial + reset + (count - 1) * (14 + later + reset)

private lemma completedSizeLimit_structural (N count : Nat) :
    completedSizeLimit N count =
      completedSyntax count (96 * modulusBits N + 390) (measurementBits N)
        (observationSizeLimit N) (resetSizeLimit N) (runtimeRecoverySizeLimit N 14) := by
  cases count with
  | zero => rfl
  | succ count =>
      simp only [completedSizeLimit, completedSyntax, initialBatchSizeLimit_literal,
        reusedBatchSizeLimit_literal, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]

/-- Expand the actual fixed code bound without exposing its executable in the budget. -/
lemma completedSizeLimit_eq_arithmetic (N count : Nat) :
    let q : Nat := Nat.clog 2 N
    let arithmetic : Nat := Nat.clog 2 (N + 1)
    let m : Nat := q / 2 + 1
    let ell : Nat := (m + 1) / 2
    let first : Nat := ell + m
    let measured : Nat := first + ell
    let qubits : Nat := measured + q
    let wide : Nat := 2 * (2 ^ 20 * (Nat.size N + ell + m + 1)) + 2
    completedSizeLimit N count =
      completedSyntax count (96 * q + 390) measured (observationSyntax arithmetic first ell)
        (9 * qubits + 5) (recoverySyntax q measured wide) := by
  rw [completedSizeLimit_structural, resetSizeLimit_literal, observationSizeLimit_eq_arithmetic,
    runtimeRecoverySizeLimit_eq_arithmetic]
  rfl

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
