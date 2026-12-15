/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports.Field

/-!
# Explicit high-payload and retained-tail conditions

The raw frame admits arbitrary original history and tail values. High payload
bits and the six actual shared-word tail positions are separately observable.
A caller supplies the expected tail values for its particular EEA boundary;
the terminal counter/history is not globally forced to zero. Internal EEA
modulus and history words use the complete capacity and may have high bits
set. HighZero applies only at actual field-value interpretation boundaries.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Frame

noncomputable section

/-- Actual high payload systems of every word, including the complete numerator. -/
def HighZero (fieldWidth : Nat) {capacity : Nat} (state : Raw capacity) : Prop :=
  ∀ port : WordPort, ∀ index : Fin capacity, fieldWidth ≤ index.val →
    (port.bit capacity index).get state = false

/-- The original first and second shared words each have exactly three real tail systems. -/
def padBit (capacity : Nat) (word : Fin 2) (index : Fin 3) :
    EncodedBit (encoding capacity) :=
  if word.val = 0 then work1ExtendedBit capacity ⟨capacity + index.val, by omega⟩
  else work2ExtendedBit capacity ⟨capacity + index.val, by omega⟩

/-- Expected values for every original first/second shared-word tail position. -/
def PadValues := Fin 2 → Fin 3 → Bool

/-- Read all six retained tail values directly from the supplied physical state. -/
def padValues {capacity : Nat} (state : Raw capacity) : PadValues :=
  fun word index => (padBit capacity word index).get state

/-- Validity explicitly names the independently expected original tail values. -/
def PadsMatch {capacity : Nat} (expected : PadValues) (state : Raw capacity) : Prop :=
  ∀ word index, (padBit capacity word index).get state = expected word index

/-- Zero tails are a particular caller boundary condition, not part of Raw. -/
def PadsZero {capacity : Nat} (state : Raw capacity) : Prop :=
  PadsMatch (fun _ _ => false) state

/-- A field boundary records its high-bit condition and the appropriate retained-tail values. -/
def Valid (fieldWidth : Nat) {capacity : Nat} (expected : PadValues)
    (state : Raw capacity) : Prop := HighZero fieldWidth state ∧ PadsMatch expected state

lemma highZero_full (capacity : Nat) (state : Raw capacity) : HighZero capacity state := by
  intro port index outside
  have inside := index.isLt
  omega

lemma padsMatch_actual (capacity : Nat) (state : Raw capacity) :
    PadsMatch (padValues state) state := fun _ _ => rfl

lemma padBit_wire_first (capacity : Nat) (index : Fin 3) :
    (padBit capacity ⟨0, by decide⟩ index).wire.val = capacity + index.val := by
  simp only [padBit, ite_true]
  rfl

lemma padBit_wire_second (capacity : Nat) (index : Fin 3) :
    (padBit capacity ⟨1, by decide⟩ index).wire.val = capacity + 3 + (capacity + index.val) := by
  simp only [padBit, one_ne_zero, ite_false]
  rfl

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Frame
