/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Gates.ClassicalMask.Bank.Word

/-!
# One word placed inside an actual owned entry

The full physical encoding may include other owned or borrowed entries.
Only the selected word is placed into this existing bank. Each complete
physical-wire equality supplies its qubit dimension without merging entries.
-/

namespace QuantumAlg.OwnedBank

open Gate.ClassicalMask

variable {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width : Nat}

/-- Select a word by its actual injective positions inside this one complete owned entry. -/
def placedWordTarget (bank : OwnedBank ctx) (physical : QubitLayout encoding.width)
    (word : EncodedBit.Word encoding width) (positions : Fin width ↪ Fin bank.count)
    (placement : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      bank.layout.wire (positions index)) : OwnedTarget ctx width :=
  bank.target positions (fun index => (congrArg QuantumWire.dimension (placement index)).symm)

/-- The target of a placed word retains precisely its original physical wires. -/
lemma placedWordTarget_sameTargets (bank : OwnedBank ctx)
    (physical : QubitLayout encoding.width) (word : EncodedBit.Word encoding width)
    (positions : Fin width ↪ Fin bank.count)
    (placement : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      bank.layout.wire (positions index)) (index : Fin width) :
    physical.toQuantum.wire (word.bit index).wire =
      (bank.placedWordTarget physical word positions placement).layout.wire
        ((bank.placedWordTarget physical word positions placement).position index) :=
  placement index

/-- A whole-bank correspondence is only one way to supply the same general word placement. -/
lemma wordTarget_eq_placed (bank : OwnedBank ctx) (physical : QubitLayout encoding.width)
    (sameBank : physical.toQuantum.wires = bank.layout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (word.bit index).wire) :
    bank.wordTarget physical sameBank word distinct =
      bank.placedWordTarget physical word (bank.wordTarget physical sameBank word distinct).position
        (bank.wordTarget_sameTargets physical sameBank word distinct) := by rfl

end QuantumAlg.OwnedBank
