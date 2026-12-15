/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget
import all QuantumAlg.Components.Encoded.BitGates.Word.Xor
import all QuantumAlg.Core.Execution.Context.Layout

/-!
# Actual owned targets of an arbitrary encoded word

The bank's original physical wire list identifies each word position. The
constructed target reuses that same ownership carrier and proves the physical
correspondence consumed by measured reset. The construction is parameterized
by the physical-bank and word widths.
-/

namespace QuantumAlg.OwnedBank

open Gate.ClassicalMask

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width : Nat}

/-- Select an arbitrary distinct encoded word inside the supplied actual owned bank. -/
def wordTarget (bank : OwnedBank ctx) (physical : QubitLayout encoding.width)
    (sameBank : physical.toQuantum.wires = bank.layout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (word.bit index).wire) : OwnedTarget ctx width :=
  bank.target
    ⟨fun index =>
      positionsOfEqualWires physical.toQuantum bank.layout sameBank (word.bit index).wire,
      fun _ _ same => distinct ((positionsOfEqualWires _ _ sameBank).injective same)⟩
    (fun index => congrArg QuantumWire.dimension
      (wireAtCorrespondingPosition physical.toQuantum bank.layout sameBank (word.bit index).wire))

/-- Every reset target is exactly the original encoded physical wire, including its dimension. -/
lemma wordTarget_sameTargets (bank : OwnedBank ctx) (physical : QubitLayout encoding.width)
    (sameBank : physical.toQuantum.wires = bank.layout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (word.bit index).wire) (index : Fin width) :
    physical.toQuantum.wire (word.bit index).wire =
      (bank.wordTarget physical sameBank word distinct).layout.wire
        ((bank.wordTarget physical sameBank word distinct).position index) :=
  (wireAtCorrespondingPosition physical.toQuantum bank.layout sameBank (word.bit index).wire).symm

end

end QuantumAlg.OwnedBank
