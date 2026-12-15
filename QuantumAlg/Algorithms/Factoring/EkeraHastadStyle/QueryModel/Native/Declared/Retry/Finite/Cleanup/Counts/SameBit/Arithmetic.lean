/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Counts

/-! # Pure natural-number bounds for the original same-bit recovery allowance -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
namespace Cleanup

open LatticeRecoveryResources

noncomputable section

private lemma recovery_affine (modulusWidth m ell coordinateWidth : Nat) :
    LatticeFixedBatchRecoveryMachine.eventCountBound modulusWidth m ell coordinateWidth =
      97_125_852 * modulusWidth + 3_183_480 * m + 3_183_840 * ell +
        291_374_880 * coordinateWidth + 8_695_564_699 := by
  have choosePairs : Nat.choose 16 2 = 120 := by decide
  norm_num [LatticeFixedBatchRecoveryMachine.eventCountBound,
    LatticeFixedBatchRecoveryMachine.nearestPlaneEnvelopeBound, RSA.shortLogRecoveryFuel,
    modularSetupCardBound, candidateScanCardBound, candidateScanWork, candidateSlotCardBound,
    quadraticGuardedCardBound, natSqrtCardBound, QuadraticPrefix.discriminantWidth,
    QuadraticPrefix.centerWidth, choosePairs]
  omega

private lemma paidBatch_affine (n ell normalization : Nat) :
    44 * (2 * n) + 198 + 16 * normalization +
      LatticeFixedBatchRecoveryMachine.eventCountBound
        (2 * n) (n + 1) ell (2 ^ 21 * (3 * n + ell + 2) + 2) =
      1_833_172_434_460_552 * n + 611_057_415_525_600 * ell +
        1_222_124_106_181_657 + 16 * normalization := by
  rw [recovery_affine]
  ring

private def paidBatchCoordinateValue (normalization : Nat)
    (widths : (Nat × Nat) × (Nat × Nat)) : Nat :=
  44 * widths.1.1 + 198 + 16 * normalization +
    LatticeFixedBatchRecoveryMachine.eventCountBound widths.1.1 widths.1.2 widths.2.1 widths.2.2

private lemma paidBatch_affine_at (n ell normalization : Nat) :
    paidBatchCoordinateValue normalization ((2 * n, n + 1), (ell, 2 ^ 21 * (3 * n + ell + 2) + 2)) =
      1_833_172_434_460_552 * n + 611_057_415_525_600 * ell +
        1_222_124_106_181_657 + 16 * normalization :=
  paidBatch_affine n ell normalization

private lemma paidBatch_normalization_zero_le (normalization n : Nat)
    (zero : normalization = 0) : 16 * normalization ≤ 544 * n := by
  omega

private lemma paidBatch_linear (n normalization : Nat) (positive : 1 ≤ n)
    (allowance : 16 * normalization ≤ 544 * n) :
    1_833_172_434_460_552 * n + 611_057_415_525_600 * ((n + 2) / 2) +
        1_222_124_106_181_657 + 16 * normalization ≤ 2 ^ 52 * n := by
  have tradeoff : (n + 2) / 2 ≤ n := by omega
  norm_num
  omega

end

end Cleanup
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
