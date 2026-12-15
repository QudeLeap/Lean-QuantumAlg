/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Gates.ClassicalMask.Bank.Word
import all QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget.Operator
import all QuantumAlg.Core.Base.Layout.Quantum.Embedding

/-!
# The complete physical inclusion of one actual owned entry

The entry equation supplies every bank wire's position in the whole runtime
context. Other entries remain in the embedding's full physical complement.
Their dimensions and states are unrestricted.
-/

namespace QuantumAlg.OwnedBank

noncomputable section

open Execution

variable {ctx : RuntimeCtx .quantum} (bank : OwnedBank ctx)

private lemma bankPosition_exists (index : Fin bank.count) :
    ∃ position : Fin ctx.systemCount,
      ctx.quantumLayout.wire position = bank.layout.wire index := by
  have present : RuntimeEntry.ownedLayout bank.key bank.layout ∈ ctx.entries := by
    rw [bank.entries]
    exact List.mem_append_right _ List.mem_cons_self
  have wirePresent : bank.layout.wire index ∈ ctx.quantumWires := by
    apply List.mem_flatMap.mpr
    exact ⟨_, present, List.mem_ofFn.mpr ⟨index, rfl⟩⟩
  rw [← RuntimeCtx.quantumLayout_wires, QuantumLayout.wires, List.mem_ofFn] at wirePresent
  exact wirePresent

/-- The real owned entry embeds in the complete runtime layout, preserving every wire record. -/
def contextEmbedding : QuantumLayout.Embedding bank.layout ctx.quantumLayout where
  position :=
    { toFun := fun index => (bankPosition_exists bank index).choose
      inj' := by
        intro left right same
        apply bank.layout.identityInjective
        exact congrArg QuantumWire.identity
          ((bankPosition_exists bank left).choose_spec.symm.trans
            ((congrArg ctx.quantumLayout.wire same).trans
              (bankPosition_exists bank right).choose_spec)) }
  wire_eq index := (bankPosition_exists bank index).choose_spec

/-- A complete qubit-bank layout names the same actual positions in the containing context. -/
def canonicalPositions {width : Nat} (physical : QubitLayout width)
    (sameBank : physical.toQuantum.wires = bank.layout.wires) : Fin width ↪ Fin ctx.systemCount :=
  (positionsOfEqualWires physical.toQuantum bank.layout sameBank).toEmbedding.trans
    bank.contextEmbedding.position

/-- The entire physical identity and dimension agree at every mapped bank position. -/
lemma canonicalPositions_wire {width : Nat} (physical : QubitLayout width)
    (sameBank : physical.toQuantum.wires = bank.layout.wires) (index : Fin width) :
    ctx.quantumLayout.wire (bank.canonicalPositions physical sameBank index) =
      physical.toQuantum.wire index :=
  (bank.contextEmbedding.wire_eq
    (positionsOfEqualWires physical.toQuantum bank.layout sameBank index)).trans
    (wireAtCorrespondingPosition physical.toQuantum bank.layout sameBank index)

/-- Canonical qubit coordinates have the actual dimensions of the selected context wires. -/
lemma canonicalPositions_dimensions {width : Nat} (physical : QubitLayout width)
    (sameBank : physical.toQuantum.wires = bank.layout.wires) (index : Fin width) :
    ((QubitLayout.canonical width).toQuantum.wire index).dimension =
      (ctx.quantumLayout.wire (bank.canonicalPositions physical sameBank index)).dimension :=
  (congrArg QuantumWire.dimension (bank.canonicalPositions_wire physical sameBank index)).symm

/-- The complete-bank map locates each real word target at its unique original context position. -/
lemma canonicalPositions_wordTarget {Data : Type} {encoding : BinaryLabelEncoding Data}
    {width : Nat} (physical : QubitLayout encoding.width)
    (sameBank : physical.toQuantum.wires = bank.layout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective (fun index => (word.bit index).wire)) (index : Fin width) :
    bank.canonicalPositions physical sameBank (word.bit index).wire =
      (bank.wordTarget physical sameBank word distinct).contextPosition index := by
  apply Eq.symm
  apply Gate.ClassicalMask.OwnedTarget.ownedTarget_contextPosition_unique
  exact congrArg QuantumWire.identity
    ((bank.canonicalPositions_wire physical sameBank (word.bit index).wire).trans
      (bank.wordTarget_sameTargets physical sameBank word distinct index))

end

end QuantumAlg.OwnedBank
