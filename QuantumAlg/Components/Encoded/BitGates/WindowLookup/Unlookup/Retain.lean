/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unlookup.Frame
import all QuantumAlg.Components.Encoded.BitGates.QubitPrimitive

/-!
# Actual query frames beside a separately supplied workspace

All original query positions keep their physical indices. The supplied
suffix is part of the complete encoding and remains disjoint from every
result, address and selector wire. This construction performs no allocation;
the enclosing execution must prepare and charge the supplied workspace.
-/

namespace QuantumAlg.EncodedBit.WindowLookup

noncomputable section

variable {Data Extra : Type} {encoding : BinaryLabelEncoding Data}

private lemma retained_injective {Index : Type} (extra : BinaryLabelEncoding Extra)
    (bits : Index → EncodedBit encoding)
    (distinct : Function.Injective (fun index => (bits index).wire)) :
    Function.Injective (fun index =>
      (BinaryLabelEncoding.prodLeftBit encoding extra (bits index)).wire) := by
  intro first second same
  apply distinct
  apply Fin.ext
  have positions := congrArg Fin.val same
  exact positions

/-- The same selector occupies the original prefix of the complete supplied bank. -/
def SelectorFrame.retainRight {width : Nat} (frame : SelectorFrame encoding width)
    (extra : BinaryLabelEncoding Extra) : SelectorFrame (.prod encoding extra) width where
  address := fun index => BinaryLabelEncoding.prodLeftBit encoding extra (frame.address index)
  stack := fun index => BinaryLabelEncoding.prodLeftBit encoding extra (frame.stack index)
  addressDistinct := retained_injective extra frame.address frame.addressDistinct
  stackDistinct := retained_injective extra frame.stack frame.stackDistinct
  separate := fun first second => GateSpec.prodLeftWire_ne extra (frame.separate first second)

/-- The unary target uses the same original result wires beside the retained workspace. -/
def UnaryFrame.retainRight {width : Nat} (frame : UnaryFrame encoding width)
    (extra : BinaryLabelEncoding Extra) : UnaryFrame (.prod encoding extra) width where
  address := fun index => BinaryLabelEncoding.prodLeftBit encoding extra (frame.address index)
  target := fun index => BinaryLabelEncoding.prodLeftBit encoding extra (frame.target index)
  addressDistinct := retained_injective extra frame.address frame.addressDistinct
  targetDistinct := retained_injective extra frame.target frame.targetDistinct
  outside := fun first second => GateSpec.prodLeftWire_ne extra (frame.outside first second)

namespace UnlookupFrame

variable {resultWidth lowWidth highRemaining : Nat}

/-- Retain the actual complete supplied suffix while reusing every original query position. -/
def retainRight (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining)
    (extra : BinaryLabelEncoding Extra) :
    UnlookupFrame (.prod encoding extra) resultWidth lowWidth highRemaining where
  result := ⟨fun index => BinaryLabelEncoding.prodLeftBit encoding extra (frame.result.bit index)⟩
  resultDistinct := retained_injective extra frame.result.bit frame.resultDistinct
  low := frame.low.retainRight extra
  lowResult := frame.lowResult
  lowResultWire := by
    intro index
    exact congrArg (BinaryLabelEncoding.prodLeftWire encoding extra) (frame.lowResultWire index)
  high := frame.high.retainRight extra
  lowAddressResult := fun first second =>
    GateSpec.prodLeftWire_ne extra (frame.lowAddressResult first second)
  highAddressResult := fun first second =>
    GateSpec.prodLeftWire_ne extra (frame.highAddressResult first second)
  highStackResult := fun first second =>
    GateSpec.prodLeftWire_ne extra (frame.highStackResult first second)
  lowHighAddress := fun first second =>
    GateSpec.prodLeftWire_ne extra (frame.lowHighAddress first second)
  lowHighStack := fun first second =>
    GateSpec.prodLeftWire_ne extra (frame.lowHighStack first second)

lemma retainRight_result_wire (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining)
    (extra : BinaryLabelEncoding Extra) (index : Fin resultWidth) :
    ((frame.retainRight extra).result.bit index).wire.val = (frame.result.bit index).wire.val := rfl

lemma retainRight_result_get (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining)
    (extra : BinaryLabelEncoding Extra) (index : Fin resultWidth) (state : Data × Extra) :
    ((frame.retainRight extra).result.bit index).get state =
      (frame.result.bit index).get state.1 := rfl

/-- Every suffix bit is a distinct actual physical system from every result system. -/
lemma retainRight_result_extra
    (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining)
    (extra : BinaryLabelEncoding Extra) (index : Fin resultWidth) (saved : EncodedBit extra) :
    ((frame.retainRight extra).result.bit index).wire ≠
      (BinaryLabelEncoding.prodRightBit encoding extra saved).wire :=
  (GateSpec.prodRightBit_wire_ne_prodLeftBit_wire encoding extra saved
    (frame.result.bit index)).symm

/-- The actual result bit flip preserves the entire suffix, with no cleanliness assumption. -/
lemma retainRight_result_flip
    (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining)
    (extra : BinaryLabelEncoding Extra) (index : Fin resultWidth) (state : Data × Extra) :
    ((frame.retainRight extra).result.bit index).flip state =
      ((frame.result.bit index).flip state.1, state.2) := rfl

end UnlookupFrame

end

end QuantumAlg.EncodedBit.WindowLookup
