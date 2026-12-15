/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.NumberTheory.SharedEEA.InverseOutput.Canonical

/-!
# Exact original-value domain for inverse-product recomputation

These pure arithmetic identities use the actual signed-EEA output word.
They do not supply a circuit, a free inverse, or caller initialization.
An enclosing physical caller must prove its saved product, restored source,
and original complete-word bound from the actual preceding instructions.
-/

namespace QuantumAlg.NumberTheory.SharedEEA.InverseOutput

/-- The numeric product of the actual saved inverse product and restored original source. -/
def recomputedValue (modulus input value : Nat) (positive : 0 < input)
    (bounded : input < modulus) : Nat :=
  (((value * (word modulus input positive bounded).val) % modulus) * input) % modulus

/-- Without a canonical original value, the actual inverse relation recovers only its residue. -/
lemma recomputedValue_mod (modulus input value : Nat) (coprime : Nat.Coprime input modulus)
    (positive : 0 < input) (bounded : input < modulus) :
    recomputedValue modulus input value positive bounded = value % modulus := by
  have inverse := word_product modulus input coprime positive bounded
  have same :
      ((((value * (word modulus input positive bounded).val) % modulus) * input : Nat) :
        ZMod modulus) =
        (value : ZMod modulus) := by
    rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul]
    calc
      ((value : ZMod modulus) * ((word modulus input positive bounded).val : ZMod modulus)) *
          (input : ZMod modulus) =
          (value : ZMod modulus) *
            ((input : ZMod modulus) * ((word modulus input positive bounded).val : ZMod modulus)) :=
        by ac_rfl
      _ = (value : ZMod modulus) := by rw [inverse, mul_one]
  exact (ZMod.natCast_eq_natCast_iff' _ _ modulus).mp same

/-- Original full-word canonicality is sufficient and necessary for exact numerical recovery. -/
lemma recomputedValue_eq_iff (modulus input value : Nat) (coprime : Nat.Coprime input modulus)
    (positive : 0 < input) (bounded : input < modulus) :
    recomputedValue modulus input value positive bounded = value ↔ value < modulus := by
  rw [recomputedValue_mod modulus input value coprime positive bounded]
  constructor
  · intro same
    have strict := Nat.mod_lt value (by omega : 0 < modulus)
    rwa [same] at strict
  · exact Nat.mod_eq_of_lt

/-- The complete original-capacity word agrees, including every high bit, on exactly that domain. -/
lemma recomputedWord_eq {capacity : Nat} (modulus input : Nat)
    (value : Fin (2 ^ capacity)) (coprime : Nat.Coprime input modulus)
    (positive : 0 < input) (bounded : input < modulus)
    (canonical : value.val < modulus) (fits : modulus ≤ 2 ^ capacity) :
    (⟨recomputedValue modulus input value.val positive bounded,
      (Nat.mod_lt _ (by omega : 0 < modulus)).trans_le fits⟩ : Fin (2 ^ capacity)) = value := by
  apply Fin.ext
  exact (recomputedValue_eq_iff modulus input value.val coprime positive bounded).mpr canonical

end QuantumAlg.NumberTheory.SharedEEA.InverseOutput
