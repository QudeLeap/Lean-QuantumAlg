/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Workspace.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Selected.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Space
import all
QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Pair.Workspace.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Util.RSA.ShortLog.Widths

/-! # Paid observation scratch fits the existing complete recovery budget -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

private lemma modulusBits_le_coordinateWidth (N : Nat) :
    modulusBits N ≤ LatticeWideLllMachine.Width N := by
  have bits : modulusBits N ≤ Nat.size N :=
    Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_size_self N))
  simp only [LatticeWideLllMachine.Width, RSA.ShortLogWidths.coordinateWidth,
    RSA.ShortLogWidths.operandWidthBound, RSA.ShortLogWidths.inputBitWidth,
    RSA.shortLogRecoveryInputBits]
  omega

/-- The original larger recovery allowance covers the paid compatibility observation scratch. -/
lemma compatibleSelectedScratch_le_recoveryWorkspace (N : Nat) :
    compatibleSelectedScratch N ≤ LatticeBatchRecoveryWorkspace.allocationSpace N +
      ClassicalRoutines.Modular.NativePower.powerSpace .quantum (modulusBits N) := by
  classical
  by_cases legal : 1 < N
  · have arithmetic := @arithmeticBits_le_modulusBits_add_one N ⟨by omega⟩
    have recoveryWidth := modulusBits_le_coordinateWidth N
    rw [compatibleSelectedScratch, ite_eq_left legal,
      LatticeBatchRecoveryWorkspace.batchAllocationSpace_eq_bits]
    intro axis
    cases axis with
    | classicalBits =>
      simp only [normalizedStageScratch,
        ClassicalRoutines.Modular.NativePower.powerSpace, SpacePool.ofShape, Pi.add_apply,
        CShape.bitWidth, LatticeBatchRecoveryWorkspace.allocationBits,
        LatticePairRecoveryWorkspace.allocationBits]
      omega
    | quantumSystems dimension =>
      simp [normalizedStageScratch,
        ClassicalRoutines.Modular.NativePower.powerSpace, SpacePool.ofShape]
  · rw [compatibleSelectedScratch, ite_eq_right legal]
    exact zero_le

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
