/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Frame.Prefix
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unitary.Split
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unlookup.Observation

/-!
# Complete lookup labels beside an arbitrary retained prefix

The original address, target XOR and table graph commute with the same
right-product injection. The prefix and the entire original label remain
explicit, including dirty target values and every named result outcome.
-/

namespace QuantumAlg.EncodedBit.WindowLookup

noncomputable section

open BinaryLabelEncoding

variable {Leading Data : Type} (leadingEncoding : BinaryLabelEncoding Leading)
  {encoding : BinaryLabelEncoding Data}

/-- Prepending systems leaves every original selector address unchanged. -/
lemma SelectorFrame.prepend_addressLabelAt {width : Nat}
    (frame : SelectorFrame encoding width) (remaining depth : Nat)
    (fits : depth + remaining = width) (offset : Nat)
    (bounded : offset + 2 ^ remaining ≤ 2 ^ width) (state : Leading × Data) :
    (frame.prepend leadingEncoding).addressLabelAt remaining depth fits offset bounded state =
      frame.addressLabelAt remaining depth fits offset bounded state.2 := by
  induction remaining generalizing depth offset with
  | zero => rfl
  | succ remaining ih =>
      change (if (frame.addressAt depth (by omega)).get state.2 then
          (frame.prepend leadingEncoding).addressLabelAt remaining (depth + 1) (by omega)
            (offset + 2 ^ remaining) (SelectorFrame.right_bound bounded) state
        else (frame.prepend leadingEncoding).addressLabelAt remaining (depth + 1) (by omega)
          offset (SelectorFrame.left_bound bounded) state) = _
      rw [ih, ih]
      rfl

/-- The actual clean selector positions are exactly the original clean selector positions. -/
lemma SelectorFrame.prepend_cleanFrom {width : Nat} (frame : SelectorFrame encoding width)
    (depth : Nat) (state : Leading × Data) :
    (frame.prepend leadingEncoding).CleanFrom depth state ↔ frame.CleanFrom depth state.2 :=
  Iff.rfl

/-- The low address retains its original value and bit order. -/
lemma UnaryFrame.prepend_prefixValue {width : Nat} (frame : UnaryFrame encoding width)
    (depth : Nat) (fits : depth ≤ width) (state : Leading × Data) :
    (frame.prepend leadingEncoding).prefixValue depth fits state =
      frame.prefixValue depth fits state.2 := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      change (frame.prepend leadingEncoding).prefixValue depth (by omega) state +
          (if (frame.address ⟨depth, by omega⟩).get state.2 then 2 ^ depth else 0) = _
      rw [ih]
      rfl

/-- The full low-address label is independent of the retained prefix. -/
lemma UnaryFrame.prepend_prefixLabel {width : Nat} (frame : UnaryFrame encoding width)
    (depth : Nat) (fits : depth ≤ width) (state : Leading × Data) :
    (frame.prepend leadingEncoding).prefixLabel depth fits state =
      frame.prefixLabel depth fits state.2 :=
  Fin.ext (frame.prepend_prefixValue leadingEncoding depth fits state)

private lemma xorConstantStep_right {width : Nat} (word : Word encoding width)
    (constant : Fin (2 ^ width)) (leading : Leading) (state : Data) :
    Word.xorConstantStep
        ⟨fun index => prodRightBit leadingEncoding encoding (word.bit index)⟩
        constant (leading, state) = (leading, Word.xorConstantStep word constant state) := by
  rw [Word.xorConstantStep_eq_indicesStep, Word.xorConstantStep_eq_indicesStep]
  have fold (indices : List (Fin width)) (state : Data) :
      Word.xorConstantIndicesStep
          ⟨fun index => prodRightBit leadingEncoding encoding (word.bit index)⟩
          indices (leading, state) =
        (leading, Word.xorConstantIndicesStep word indices state) := by
    induction indices generalizing state with
    | nil => rfl
    | cons index rest ih =>
        change Word.xorConstantIndicesStep
            ⟨fun index => prodRightBit leadingEncoding encoding (word.bit index)⟩
            rest (leading, (word.bit index).flip state) =
          (leading, Word.xorConstantIndicesStep word rest ((word.bit index).flip state))
        exact ih _
  exact fold _ state

/-- The same target word occupies its shifted positions outside the same selector wires. -/
def LookupTarget.prepend {addressWidth wordWidth : Nat}
    {frame : SelectorFrame encoding addressWidth} (target : LookupTarget frame wordWidth) :
    LookupTarget (frame.prepend leadingEncoding) wordWidth where
  word := ⟨fun index => prodRightBit leadingEncoding encoding (target.word.bit index)⟩
  distinct := by
    intro first second same
    exact target.distinct (right_wire_injective leadingEncoding same)
  outsideAddress := fun bit index same =>
    target.outsideAddress bit index (right_wire_injective leadingEncoding same)
  outsideStack := fun bit index same =>
    target.outsideStack bit index (right_wire_injective leadingEncoding same)

/-- The complete dirty-target lookup action keeps the whole retained prefix unchanged. -/
lemma splitLookupStep_prepend {addressWidth wordWidth : Nat}
    (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
    (table : Bool → Fin (2 ^ addressWidth) → Fin (2 ^ wordWidth)) (state : Leading × Data) :
    splitLookupStep (frame.prepend leadingEncoding) (target.prepend leadingEncoding) table state =
      (state.1, splitLookupStep frame target table state.2) := by
  unfold splitLookupStep
  rw [frame.prepend_addressLabelAt]
  exact xorConstantStep_right leadingEncoding target.word _ state.1 state.2

/-- The complete split address selects the same original table entry. -/
lemma UnlookupFrame.prepend_tableAt {resultWidth lowWidth highRemaining : Nat}
    (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining)
    (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) → Fin (2 ^ resultWidth))
    (state : Leading × Data) :
    (frame.prepend leadingEncoding).tableAt table state = frame.tableAt table state.2 := by
  change table ((frame.high.stack ⟨0, by omega⟩).get state.2)
      ((frame.high.prepend leadingEncoding).addressLabelAt
        highRemaining 0 (by omega) 0 (by omega) state)
      ((frame.low.prepend leadingEncoding).prefixLabel lowWidth (Nat.le_refl _) state) = _
  rw [frame.high.prepend_addressLabelAt, frame.low.prepend_prefixLabel]
  rfl

/-- The same-table graph refers to exactly the original result and address values. -/
lemma UnlookupFrame.prepend_graph {resultWidth lowWidth highRemaining : Nat}
    (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining)
    (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) → Fin (2 ^ resultWidth))
    (state : Leading × Data) :
    (frame.prepend leadingEncoding).Graph table state ↔ frame.Graph table state.2 := by
  unfold UnlookupFrame.Graph
  rw [frame.prepend_tableAt]
  rfl

/-- Naming any actual result outcome preserves the complete retained prefix. -/
lemma UnlookupFrame.prepend_resultSetConstant {resultWidth lowWidth highRemaining : Nat}
    (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining)
    (value : Fin (2 ^ resultWidth)) (state : Leading × Data) :
    resultSetConstant (frame.prepend leadingEncoding).result value state =
      (state.1, resultSetConstant frame.result value state.2) := by
  unfold resultSetConstant
  exact xorConstantStep_right leadingEncoding frame.result _ state.1 state.2

end

end QuantumAlg.EncodedBit.WindowLookup
