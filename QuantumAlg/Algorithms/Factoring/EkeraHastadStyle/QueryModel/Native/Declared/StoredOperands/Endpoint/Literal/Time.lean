/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.QuantumTime
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source

/-! # The original Ekerå–Håstad clock allowance in public size arithmetic -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

/-- Expand the original parallel two-word Fourier limit and unchanged reset count. -/
lemma completedQuantumTimeLimit_eq_arithmetic (N count : Nat) :
    let q := Nat.clog 2 N
    let m := q / 2 + 1
    let ell := (m + 1) / 2
    let first := ell + m
    let bank := first + ell + q
    completedQuantumTimeLimit N count =
      16 * count * (2 + max
        (first + 5 * Nat.choose first 2 + (if first / 2 = 0 then 0 else 3))
        (ell + 5 * Nat.choose ell 2 + (if ell / 2 = 0 then 0 else 3))) +
        (17 * count - 1) * (if bank = 0 then 0 else 1) := rfl

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
