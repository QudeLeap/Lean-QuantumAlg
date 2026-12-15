/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Space
import all
  QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Instances.Native.RSA2048.Allocation

/-! # Actual recovery scratch at the fixed RSA width -/

namespace QuantumAlg.Factoring.RSA2048.Measured.Runtime

open Execution EkeraHastadStyle.Canonical

noncomputable section

lemma recoveryScratch_classicalBits {N : Nat} (model : NativeRSA2048.FixedWidthModel N) :
    RSA.Measured.Runtime.RecoveryScratch N .classicalBits = 1_053_147_832_711 := by
  have scalar (bits width : Nat) :
      (SpacePool.ofShape (.bits bits) +
        ClassicalRoutines.Modular.NativePower.powerSpace .quantum width : SpacePool .quantum)
        .classicalBits =
        bits + (8 * width + 2) := rfl
  have projection := scalar (LatticeBatchRecoveryWorkspace.allocationBits N) (modulusBits N)
  change
    (LatticeBatchRecoveryWorkspace.allocationSpace (kind := .quantum) N +
      ClassicalRoutines.Modular.NativePower.powerSpace .quantum
        (modulusBits N) : SpacePool .quantum)
        .classicalBits = _
  rw [LatticeBatchRecoveryWorkspace.batchAllocationSpace_eq_bits, projection,
    NativeRSA2048.model_recoveryAllocationBits_eq model, NativeRSA2048.model_modulusBits_eq model]
  norm_num [NativeRSA2048.modulusBits, NativeRSA2048.primeBits]

end

end QuantumAlg.Factoring.RSA2048.Measured.Runtime
