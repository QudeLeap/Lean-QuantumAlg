/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Slot

/-! # Every literal candidate in the full actual recovery scan -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

noncomputable section

open Execution

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {coordinateWidth modulusWidth : Nat}

private lemma runtimeOffsets_size
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth)
    (offsets : List NumberTheory.IntegerPoint3) :
    (LatticeCandidateScan.runtimeOffsets (model := model) refs offsets).size +
        offsets.length * 3 =
      1 + offsets.length * (runtimeSlotSizeLimit coordinateWidth + 1) := by
  induction offsets with
  | nil =>
      simp only [LatticeCandidateScan.runtimeOffsets, Circuit.circuit_id_size, List.length_nil,
        Nat.zero_mul, Nat.add_zero]
  | cons offset rest inductionResult =>
      have slot := runtimeSlot_size (model := model) offset refs
      rw [LatticeCandidateScan.runtimeOffsets, Circuit.circuit_seq_size, List.length_cons,
        Nat.add_mul, Nat.add_mul]
      omega

/-- The one paid initialization precedes the original complete offset list. -/
def runtimeScanSizeLimit (coordinateWidth : Nat) : Nat :=
  3 + LatticeCandidateScan.offsets.toList.length * (runtimeSlotSizeLimit coordinateWidth + 1)

lemma runtimeScan_size
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth) :
    (LatticeCandidateScanInitialized.runtimeInto (model := model) refs).size +
        LatticeCandidateScan.offsets.toList.length * 3 =
      runtimeScanSizeLimit coordinateWidth := by
  have initial :
      (LatticeCandidateSelectorInit.clearAcceptedInto (model := model) refs.selector.selection
        ).size = 1 := rfl
  have offsets := runtimeOffsets_size (model := model) refs LatticeCandidateScan.offsets.toList
  rw [LatticeCandidateScanInitialized.runtimeInto, Circuit.circuit_seq_size, initial,
    LatticeCandidateScan.runtimeInto]
  unfold runtimeScanSizeLimit
  omega

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
