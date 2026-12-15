/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.EllipticCurve.Resources.Bounds
import all QuantumAlg.Algorithms.EllipticCurve.Resources.Bounds
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Storage

/-! # Both classical bit allowances of the generated solver -/

namespace QuantumAlg.EllipticCurve.LogicalResources

noncomputable section

open FixedPrime.Classical

variable (p w s : Nat) (prime : p.Prime) (large : 3 < p) (fits : p < 2 ^ w)

/-- With no attempt the only additional cell holds the optional answer. -/
public lemma empty_space :
    let limits := ceilings p w s 0 prime large fits
    limits.auxiliaryBits = s + 5 ∧ limits.residentBits = s + 5 + (7 * w + s + 4) :=
  ⟨Storage.auxiliary_eq w s 0, Storage.resident_eq w s 0⟩

/-- All positive attempt counts reuse the verifier, retained bases and one table bank. -/
public lemma positive_space (later : Nat) :
    let limits := ceilings p w s (later + 1) prime large fits
    let bits := s + 4
    let tables := 2 * ((s + 3) / 16 + 1)
    let scan := 3 * w + s + 3 + max (36 * w + 42) bits
    let draw := 2 * w + s + 1 + max (4 * s + 2) (37 * w + 43)
    let bases := 30 * w + 39 + 2 * w * tables
    let prepare := max scan (max draw bases + (2 * w + 1)) + (s + 6)
    let retained := 12 * w + 9 + 4 * bits + 2 * w * tables
    let parity := ((w - 1).log2 - 1 + 3) * w
    let window := 5 * 65536 * w + max (17 * w + 36) (3 * w + 1 + parity)
    let checker := max (36 * bits + 44) (37 * w + 43)
    let scratch := max (max draw (w + w)) (max window (max checker (s + 5)))
    let allowance := max prepare (max (retained + 2 * (s + 5)) (scratch + retained))
    limits.auxiliaryBits = allowance ∧ limits.residentBits = allowance + (7 * w + s + 4) := by
  have wide : ¬ w < 3 := by
    intro narrow
    have small : p < 4 := fits.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two
      (show w ≤ 2 by omega))
    omega
  have equal : Storage.window w = 5 * 65536 * w +
      max (17 * w + 36) (3 * w + 1 + ((w - 1).log2 - 1 + 3) * w) := by
    simp only [Storage.window, ite_eq_right wide]
  have a := Storage.auxiliary_eq w s (later + 1)
  have b := Storage.resident_eq w s (later + 1)
  simp only [Storage.auxiliary, Storage.measured, equal] at a b
  exact ⟨a, b⟩

end

end QuantumAlg.EllipticCurve.LogicalResources
