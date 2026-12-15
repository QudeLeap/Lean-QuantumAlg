/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Complete
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Scan

/-! # Shared literal size of the actual borrowed-modulus recovery -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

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

/-- Static size of the original fully stored pair enumeration at its configured capacity. -/
def recoverySizeArithmetic (q measured wide additionalMembers : Nat) : Nat :=
  let power := 18 * q + 12
  let scan := 3 + (85 * 69 ^ 2) * (18 * wide + 12 + 119 + 1)
  let pair := 12 * measured + 1022 + power + scan
  166 + (35 + power + (1 + Nat.choose (additionalMembers + 2) 2 * (pair + 1)))

lemma runtimeRecoverySizeLimit_eq_arithmetic (N additionalMembers : Nat) :
    let q : Nat := Nat.clog 2 N
    let m : Nat := q / 2 + 1
    let ell : Nat := (m + 1) / 2
    let wide : Nat := 2 * (2 ^ 20 * (Nat.size N + ell + m + 1)) + 2
    runtimeRecoverySizeLimit N additionalMembers =
      recoverySizeArithmetic q ((ell + m) + ell) wide additionalMembers := by
  simp only [runtimeRecoverySizeLimit, recoveryWorkspaceCount_closed, runtimeRecoveryBodySizeLimit,
    pairFoldSizeLimit, runtimePairSizeLimit, runtimeScanSizeLimit_eq_arithmetic,
    recoverySizeArithmetic]
  rfl

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
