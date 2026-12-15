/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.SpaceCoordinates

/-!
# Literal resident and auxiliary coordinates of the original EH bank

Recovery borrows the existing modulus instead of storing a second copy.
The caller word contributes to resident space alone.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

/-- The exact original fixed-bank allowance as explicit native counts. -/
lemma additionalSpace_eq_counts (N count : Nat) :
    Retry.Finite.additionalSpace N count =
      SpacePool.ofCounts (kind := .quantum)
        [(.quantumSystems 2, Retry.Finite.Cleanup.qubitBound N count),
          (.classicalBits, Retry.Finite.Cleanup.classicalBitBound N count)] := by
  ext axis
  cases axis with
  | classicalBits =>
      rw [Retry.Finite.Cleanup.declaredCleanup_additionalSpace_classicalBits]
      simp [SpacePool.ofCounts]
  | quantumSystems dimension =>
      rw [Retry.Finite.Cleanup.declaredCleanup_additionalSpace_quantum]
      simp [SpacePool.ofCounts]

/-- The literal resident counts include the real borrowed modulus width. -/
lemma residentSpace_eq_counts (N count : Nat) :
    Retry.Finite.additionalSpace N count +
      (borrowedContext (.empty : RuntimeCtx .quantum) N).residentSpace =
      SpacePool.ofCounts (kind := .quantum)
        [(.quantumSystems 2, Retry.Finite.Cleanup.qubitBound N count),
          (.classicalBits,
            Retry.Finite.Cleanup.classicalBitBound N count + (arithmeticBits N + 1))] := by
  rw [additionalSpace_eq_counts, borrowedContext, RuntimeCtx.residentSpace_addBorrowedInput,
    RuntimeCtx.residentSpace_empty, add_zero]
  ext axis
  cases axis <;> simp [SpacePool.ofCounts, SpacePool.ofShape, CShape.bitWidth]

/-- The literal auxiliary counts retain the single-bank allocation. -/
lemma auxiliarySpace_eq_counts (N count : Nat) :
    Retry.Finite.additionalSpace N count +
      (borrowedContext (.empty : RuntimeCtx .quantum) N).auxiliarySpace =
      SpacePool.ofCounts (kind := .quantum)
        [(.quantumSystems 2, Retry.Finite.Cleanup.qubitBound N count),
          (.classicalBits, Retry.Finite.Cleanup.classicalBitBound N count)] := by
  rw [borrowedContext, RuntimeCtx.auxiliarySpace_addBorrowedInput, RuntimeCtx.auxiliarySpace_empty,
    add_zero, additionalSpace_eq_counts]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
