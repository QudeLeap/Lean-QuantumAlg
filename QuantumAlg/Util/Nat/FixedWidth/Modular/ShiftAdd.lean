/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-! # Low-to-high modular multiplication with a retained source history -/

namespace QuantumAlg.Nat.FixedWidth.ModularShiftAdd

/-- A selected low-bit addition followed by doubled-source multiplication appends that bit. -/
lemma selected_double_step (modulus source accumulator higher : Nat) (bit : Bool) :
    ((if bit then (source + accumulator) % modulus else accumulator) +
        higher * ((source + source) % modulus)) % modulus =
      (accumulator + (bit.toNat + 2 * higher) * source) % modulus := by
  cases bit with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.zero_add]
      calc
        _ = (accumulator + higher * (source + source)) % modulus := by
          rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]
        _ = _ := by congr 1; ring
  | true =>
      simp only [↓reduceIte, Bool.toNat_true]
      calc
        _ = ((source + accumulator) + higher * (source + source)) % modulus := by
          rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod_mod, ← Nat.add_mod]
        _ = _ := by congr 1; ring

end QuantumAlg.Nat.FixedWidth.ModularShiftAdd
