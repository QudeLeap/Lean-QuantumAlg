/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.RuntimeModulus.Swap

/-!
# Actual selected addition and reversible saved-word doubling

Even moduli need no inverse of two. Two actual modular additions compute a
doubled source in a zero word, and the old source is retained on the supplied
history word. Reversing the same syntax later restores that word to zero.
-/

namespace QuantumAlg.MAU.Multiplication.RuntimeModulus

noncomputable section

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding
open QuantumAlg.MAU.ModularAddition.RuntimeModulus (body arithmeticBody)


def addGates (n count : Nat) : List (GateSpec (encoding n count)) := rootGates n count (body n)

lemma addGates_step (n count : Nat) (state : Registers n count) :
    stepList (addGates n count) state = modifyRoot n count (arithmeticBody n) state := by
  have action : stepList (body n) = arithmeticBody n :=
    funext (QuantumAlg.MAU.ModularAddition.RuntimeModulus.body_step n)
  rw [addGates, rootGates_step, action]

def controlBit (n count : Nat) : EncodedBit (encoding n (count + 1)) :=
  prodRightBit (encoding n count) (suffixEncoding n)
    (prodRightBit (finIdentity n) ExternalWord.flags (prodLeftBit .bool .bool boolBit))

def controlWork (n count : Nat) : EncodedBit (encoding n (count + 1)) :=
  prodRightBit (encoding n count) (suffixEncoding n)
    (prodRightBit (finIdentity n) ExternalWord.flags (prodRightBit .bool .bool boolBit))

private lemma control_work_ne (n count : Nat) :
    (controlBit n count).wire ≠ (controlWork n count).wire := by
  intro same
  have values := congrArg Fin.val same
  change (encoding n count).width + (n + 0) =
    (encoding n count).width + (n + (1 + 0)) at values
  omega

private lemma selected_disjoint (n count : Nat) (bit : EncodedBit (suffixEncoding n))
    (gate : GateSpec (encoding n (count + 1)))
    (present : gate ∈ (addGates n count).map (GateSpec.prodLeft (suffixEncoding n))) :
    GateSpec.bitDisjoint (prodRightBit (encoding n count) (suffixEncoding n) bit) gate := by
  obtain ⟨original, _, rfl⟩ := List.mem_map.mp present
  exact GateSpec.bitDisjoint_prodLeft_rightBit (encoding n count) (suffixEncoding n) bit original

/-- Coherent control reads the actual stored quantum multiplier bit. -/
def selectedGates (n count : Nat) : List (GateSpec (encoding n (count + 1))) :=
  listWithDirtyControl (controlBit n count) (controlWork n count)
    ((addGates n count).map (GateSpec.prodLeft (suffixEncoding n)))
    (selected_disjoint n count _) (selected_disjoint n count _) (control_work_ne n count)

lemma selectedGates_step (n count : Nat) (state : Registers n (count + 1)) :
    stepList (selectedGates n count) state =
      (if state.2.2.1 then modifyRoot n count (arithmeticBody n) state.1 else state.1,
        state.2) := by
  erw [selectedGates, listWithDirtyControl_step]
  change (if state.2.2.1 then
    stepList ((addGates n count).map (GateSpec.prodLeft (suffixEncoding n))) state
    else state) = _
  erw [stepList_prodLeft, addGates_step]
  cases state.2.2.1 <;> rfl

/-- Save the original source on the supplied history word, using two paid additions. -/
def prepareGates (n count : Nat) : List (GateSpec (encoding n (count + 1))) :=
  swapHistory n count ++ addGates n (count + 1) ++ addGates n (count + 1) ++
    swapSourceTarget n (count + 1) ++ swapHistory n count

/-- Exact inverse syntax restores the entire supplied frame, for all labels. -/
lemma prepare_reverse_restores (n count : Nat) (state : Registers n (count + 1)) :
    stepList (prepareGates n count).reverse (stepList (prepareGates n count) state) = state :=
  stepList_reverse_stepList (prepareGates n count) state

end

end QuantumAlg.MAU.Multiplication.RuntimeModulus
