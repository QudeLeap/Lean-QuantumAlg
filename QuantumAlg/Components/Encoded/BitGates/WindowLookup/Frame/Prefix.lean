/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.BinaryLabelEncoding
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unlookup.Frame

/-!
# Existing lookup and unlookup frames beside a retained prefix

Every result, address and selector lens is lifted through the same right
product injection. The unary result embedding and every disjointness fact
refer to the same original systems. No new storage, measurement, selector
or query execution is introduced by this coordinate construction.
-/

namespace QuantumAlg.EncodedBit.WindowLookup

noncomputable section

open BinaryLabelEncoding

variable {Prefix Data : Type} (prefixEncoding : BinaryLabelEncoding Prefix)
  {encoding : BinaryLabelEncoding Data}

private lemma right_wire_injective : Function.Injective (prodRightWire prefixEncoding encoding)
      := by
  intro first second same
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val same)

/-- The existing address and stack retain their order after the unchanged prefix. -/
def SelectorFrame.prepend {width : Nat} (frame : SelectorFrame encoding width) :
    SelectorFrame (.prod prefixEncoding encoding) width where
  address := fun index => prodRightBit prefixEncoding encoding (frame.address index)
  stack := fun index => prodRightBit prefixEncoding encoding (frame.stack index)
  addressDistinct := by
    intro first second same
    exact frame.addressDistinct (right_wire_injective prefixEncoding same)
  stackDistinct := by
    intro first second same
    exact frame.stackDistinct (right_wire_injective prefixEncoding same)
  separate := by
    intro address stack same
    exact frame.separate address stack (right_wire_injective prefixEncoding same)

/-- The same unary targets and low address are retained at their shifted physical positions. -/
def UnaryFrame.prepend {width : Nat} (frame : UnaryFrame encoding width) :
    UnaryFrame (.prod prefixEncoding encoding) width where
  address := fun index => prodRightBit prefixEncoding encoding (frame.address index)
  target := fun index => prodRightBit prefixEncoding encoding (frame.target index)
  addressDistinct := by
    intro first second same
    exact frame.addressDistinct (right_wire_injective prefixEncoding same)
  targetDistinct := by
    intro first second same
    exact frame.targetDistinct (right_wire_injective prefixEncoding same)
  outside := by
    intro address target same
    exact frame.outside address target (right_wire_injective prefixEncoding same)

/-- All measured result bits and their exact low/high unlookup geometry share one injection. -/
def UnlookupFrame.prepend {resultWidth lowWidth highRemaining : Nat}
    (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining) :
    UnlookupFrame (.prod prefixEncoding encoding) resultWidth lowWidth highRemaining where
  result := ⟨fun index => prodRightBit prefixEncoding encoding (frame.result.bit index)⟩
  resultDistinct := by
    intro first second same
    exact frame.resultDistinct (right_wire_injective prefixEncoding same)
  low := frame.low.prepend prefixEncoding
  lowResult := frame.lowResult
  lowResultWire := fun index => congrArg (prodRightWire prefixEncoding encoding)
      (frame.lowResultWire index)
  high := frame.high.prepend prefixEncoding
  lowAddressResult := by
    intro address resultIndex same
    exact frame.lowAddressResult address resultIndex (right_wire_injective prefixEncoding same)
  highAddressResult := by
    intro address resultIndex same
    exact frame.highAddressResult address resultIndex (right_wire_injective prefixEncoding same)
  highStackResult := by
    intro stack resultIndex same
    exact frame.highStackResult stack resultIndex (right_wire_injective prefixEncoding same)
  lowHighAddress := by
    intro lowAddress highAddress same
    exact frame.lowHighAddress lowAddress highAddress (right_wire_injective prefixEncoding same)
  lowHighStack := by
    intro lowAddress highStack same
    exact frame.lowHighStack lowAddress highStack (right_wire_injective prefixEncoding same)

/-- Reading a transported result is exactly reading the same original result field. -/
lemma UnlookupFrame.prepend_result_get {resultWidth lowWidth highRemaining : Nat}
    (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining)
    (index : Fin resultWidth) (state : Prefix × Data) :
    ((frame.prepend prefixEncoding).result.bit index).get state =
      (frame.result.bit index).get state.2 := rfl

/-- The entire measured result has the same width; its position changes only by the prefix width. -/
lemma UnlookupFrame.prepend_result_wire {resultWidth lowWidth highRemaining : Nat}
    (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining)
    (index : Fin resultWidth) :
    ((frame.prepend prefixEncoding).result.bit index).wire.val =
      prefixEncoding.width + (frame.result.bit index).wire.val := rfl

end

end QuantumAlg.EncodedBit.WindowLookup
