/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Recovery.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Workspace.Space

/-! # New operand scopes fit the original larger borrowed-modulus recovery scratch -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines

noncomputable section

private lemma arithmeticBits_le_modulusBits_succ (N : Nat) :
    arithmeticBits N ≤ modulusBits N + 1 := by
  apply Nat.clog_le_of_le_pow
  have represented : N ≤ 2 ^ modulusBits N :=
    Nat.le_pow_clog (by decide : 1 < 2) N
  have positive : 0 < 2 ^ modulusBits N := by positivity
  rw [pow_succ]
  omega

/-- The new operand and powering cells fit the original independent larger scratch allowance. -/
lemma observationScratchSpace_le_recoverySpace (N : Nat) :
    observationScratchSpace N ≤ Batch.Recovery.recoverySpace N := by
  intro axis
  rw [Batch.Recovery.recoverySpace, LatticeBatchRecoveryWorkspace.batchAllocationSpace_eq_bits]
  cases axis with
  | classicalBits =>
    have width := arithmeticBits_le_modulusBits_succ N
    simp only [observationScratchSpace, Modular.NativePower.Runtime.Borrowed.scratch,
      SpacePool.ofShape, Pi.add_apply, CShape.bitWidth,
      LatticeBatchRecoveryWorkspace.allocationBits, LatticePairRecoveryWorkspace.allocationBits]
    omega
  | quantumSystems dimension =>
    simp [observationScratchSpace, Modular.NativePower.Runtime.Borrowed.scratch, SpacePool.ofShape]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
