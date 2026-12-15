/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame

/-!
# Numerical field readouts of complete physical capacity words

A smaller field width changes the readout only. Every higher payload bit and
all original tails remain in the actual frame. Callers establish their own
high-bit and retained-tail invariants at the appropriate arithmetic boundary.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Frame.Field

noncomputable section

/-- Read exactly the low field bits of an existing complete unsigned capacity word. -/
def lowWord (fieldWidth : Nat) {capacity : Nat} (word : Fin (2 ^ capacity)) :
    Fin (2 ^ fieldWidth) :=
  BitVec.equivFin ((BitVec.equivFin.symm word).setWidth fieldWidth)

lemma lowWord_testBit (fieldWidth : Nat) {capacity : Nat} (word : Fin (2 ^ capacity))
    (index : Fin fieldWidth) :
    (lowWord fieldWidth word).val.testBit index.val = word.val.testBit index.val := by
  change ((BitVec.equivFin.symm word).setWidth fieldWidth).getLsbD index.val = _
  rw [BitVec.getLsbD_setWidth]
  simp only [index.isLt, decide_true, Bool.true_and]
  rfl

lemma lowWord_self (capacity : Nat) (word : Fin (2 ^ capacity)) :
    lowWord capacity word = word := by
  unfold lowWord
  rw [BitVec.setWidth_eq]
  exact BitVec.equivFin.apply_symm_apply word

/-- A physical field bit selects the original numerical index within full capacity. -/
def index {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (bit : Fin fieldWidth) : Fin capacity := ⟨bit.val, by have bound := bit.isLt; omega⟩

lemma index_value {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (bit : Fin fieldWidth) : (index within bit).val = bit.val := rfl

lemma index_injective {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity) :
    Function.Injective (index within) := by
  intro first second same
  apply Fin.ext
  exact congrArg (fun position : Fin capacity => position.val) same

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Frame.Field
