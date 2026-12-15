/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.Space.Axes
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Borrowed.Run

/-! # Resident and auxiliary space including the actual borrowed modulus -/

namespace QuantumAlg.Factoring.RSA2048.Measured.Runtime

open Execution EkeraHastadStyle.Canonical
open RSA.Measured.Runtime

noncomputable section

attribute [local instance] RSA.Configuration.rsa2048

/-- The only new incoming resident cell is the actual 2,049-bit borrowed modulus word. -/
lemma canonical_resident_eq_literal {N : Nat} (model : NativeRSA2048.FixedWidthModel N) :
    (borrowedContext (.empty : RuntimeCtx .quantum) N).residentSpace + runtimeSpaceLimit N 4 =
      SpacePool.ofCounts
        [(.classicalBits, 1_053_148_168_835), (.quantumSystems 2, 4_100)] := by
  rw [borrowedContext, RuntimeCtx.residentSpace_addBorrowedInput, RuntimeCtx.residentSpace_empty,
    runtimeSpaceLimit_eq_literal model, NativeRSA2048.model_arithmeticBits_eq model]
  funext axis
  cases axis with
  | classicalBits => rfl
  | quantumSystems dimension =>
      change 0 + 0 + _ = _
      have different :
          (SpaceAxis.classicalBits : SpaceAxis .quantum) ≠ .quantumSystems dimension := by
        intro impossible
        cases impossible
      simp only [Nat.zero_add, SpacePool.spacePool_ofCounts_cons, ite_eq_right different]

/-- Borrowing adds no auxiliary cell to the same physical allocation. -/
lemma canonical_auxiliary_eq_literal {N : Nat} (model : NativeRSA2048.FixedWidthModel N) :
    (borrowedContext (.empty : RuntimeCtx .quantum) N).auxiliarySpace + runtimeSpaceLimit N 4 =
      SpacePool.ofCounts
        [(.classicalBits, 1_053_148_166_786), (.quantumSystems 2, 4_100)] := by
  rw [borrowedContext, RuntimeCtx.auxiliarySpace_addBorrowedInput, RuntimeCtx.auxiliarySpace_empty,
    zero_add, runtimeSpaceLimit_eq_literal model]

end

end QuantumAlg.Factoring.RSA2048.Measured.Runtime
