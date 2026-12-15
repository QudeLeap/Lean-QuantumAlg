/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Selector
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports.Field
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unlookup.Frame

/-!
# Actual field-result and unary reuse positions in the complete window bank

Field width and physical point capacity remain independent. Every unary
position belongs to the real result word by an explicit capacity certificate;
the enclosing query shape must supply that certificate. Address order and
all physical high-word, selector-deficit and point-history systems remain
unchanged. These coordinates do not assert that a reset has been executed.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open EncodedBit.WindowLookup MAU.Inversion.SharedEEA

section Result

variable {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)

/-- The result consists only of the requested field bits on an existing complete point word. -/
def resultWord (port : WordPort) : EncodedBit.Word (encoding capacity) fieldWidth :=
  ⟨fun index => pointBit capacity (port.fieldBit within index)⟩

lemma resultWord_wire (port : WordPort) (index : Fin fieldWidth) :
    ((resultWord within port).bit index).wire.val =
      port.physicalIndex capacity (Frame.Field.index within index) :=
  port.fieldBit_wire within index

lemma resultWord_get (port : WordPort) (index : Fin fieldWidth) (state : Raw capacity) :
    ((resultWord within port).bit index).get state =
      (port.fieldValue fieldWidth state.1).val.testBit index.val :=
  port.fieldBit_get within index state.1

lemma resultWord_distinct (port : WordPort) :
    Function.Injective (fun index => ((resultWord within port).bit index).wire) := by
  intro left right same
  apply port.fieldBit_index_injective within
  apply Fin.ext
  exact congrArg (fun wire : Fin (encoding capacity).width => wire.val) same

lemma resultWord_address (port : WordPort) (index : Fin fieldWidth) (address : Fin 15) :
    ((resultWord within port).bit index).wire ≠ (addressBit capacity address).wire :=
  point_address_disjoint capacity _ address

lemma resultWord_pool (port : WordPort) (index : Fin fieldWidth) (prefixIndex : Fin 15) :
    ((resultWord within port).bit index).wire ≠ (poolPrefixBit capacity prefixIndex).wire := by
  intro same
  have positions := congrArg Fin.val same
  rw [resultWord_wire, poolPrefixBit_wire] at positions
  have indexBound := index.isLt
  have originalWidth := MAU.Inversion.SharedEEA.encoding_width capacity
  have scanWidth := Scanned.encoding_width capacity
  have frameWidth := Frame.encoding_width capacity
  unfold NumberTheory.SharedEEA.ScanMetadata.poolWidth
    NumberTheory.SharedEEA.ScanMetadata.addressWidth at scanWidth
  split_ifs at positions <;> cases port <;>
    simp only [WordPort.physicalIndex, Frame.Field.index] at positions <;>
    unfold poolWordWidth at * <;> omega

lemma resultWord_stream (port : WordPort) (index : Fin fieldWidth) (stream : Fin 2) :
    ((resultWord within port).bit index).wire ≠ (streamBit capacity stream).wire := by
  intro same
  have positions := congrArg Fin.val same
  rw [resultWord_wire, streamBit_wire] at positions
  have indexBound := index.isLt
  have scanWidth := Scanned.encoding_width capacity
  unfold NumberTheory.SharedEEA.ScanMetadata.poolWidth
    NumberTheory.SharedEEA.ScanMetadata.addressWidth at scanWidth
  split_ifs at positions <;> cases port <;>
    simp only [WordPort.physicalIndex, Frame.Field.index] at positions <;> omega

lemma resultWord_stack (port : WordPort) (index : Fin fieldWidth) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (stack : Fin (width + 1)) :
    ((resultWord within port).bit index).wire ≠
      (selectorStack capacity stream width bounded stack).wire := by
  refine Fin.cases ?_ (fun prefixIndex => ?_) stack
  · exact resultWord_stream within port index stream
  · exact resultWord_pool within port index _

end Result

/-- The low address is the genuine least-significant-first suffix of the full address. -/
def lowAddress (capacity highRemaining lowWidth : Nat)
    (bounded : highRemaining + lowWidth ≤ 15) (index : Fin lowWidth) :
    EncodedBit (encoding capacity) :=
  addressBit capacity ⟨highRemaining + lowWidth - 1 - index.val, by omega⟩

lemma lowAddress_distinct (capacity highRemaining lowWidth : Nat)
    (bounded : highRemaining + lowWidth ≤ 15) :
    Function.Injective
      (fun index => (lowAddress capacity highRemaining lowWidth bounded index).wire) := by
  intro left right same
  apply Fin.ext
  have addresses := congrArg (fun bit : Fin 15 => bit.val)
      (addressBit_injective capacity same)
  change highRemaining + lowWidth - 1 - left.val =
    highRemaining + lowWidth - 1 - right.val at addresses
  have leftBound := left.isLt
  have rightBound := right.isLt
  omega

/-- Every unary system is an existing measured result position, justified by the actual width. -/
def lowResult (fieldWidth lowWidth : Nat) (fits : 2 ^ lowWidth ≤ fieldWidth) :
    Fin (2 ^ lowWidth) ↪ Fin fieldWidth where
  toFun index := ⟨index.val, lt_of_lt_of_le index.isLt fits⟩
  inj' := fun _ _ same => Fin.ext (congrArg (fun bit : Fin fieldWidth => bit.val) same)

variable {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)

/-- The actual low-address unary frame reuses only the certified result positions. -/
def unary (port : WordPort) (highRemaining lowWidth : Nat)
    (addressBound : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ fieldWidth) :
    UnaryFrame (encoding capacity) lowWidth where
  address := lowAddress capacity highRemaining lowWidth addressBound
  target index := (resultWord within port).bit (lowResult fieldWidth lowWidth fits index)
  addressDistinct := lowAddress_distinct capacity highRemaining lowWidth addressBound
  targetDistinct := fun _ _ same =>
    (lowResult fieldWidth lowWidth fits).injective (resultWord_distinct within port same)
  outside := fun _ _ => (resultWord_address within port _ _).symm

/-- Every separation field follows from actual physical wires at the supplied capacity. -/
def unlookup (stream : Fin 2) (port : WordPort) (highRemaining lowWidth : Nat)
    (addressBound : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ fieldWidth) :
    UnlookupFrame (encoding capacity) fieldWidth lowWidth highRemaining where
  result := resultWord within port
  resultDistinct := resultWord_distinct within port
  low := unary within port highRemaining lowWidth addressBound fits
  lowResult := lowResult fieldWidth lowWidth fits
  lowResultWire _ := rfl
  high := selector capacity stream highRemaining (by omega)
  lowAddressResult := fun _ _ => (resultWord_address within port _ _).symm
  highAddressResult := fun _ _ => (resultWord_address within port _ _).symm
  highStackResult := fun stack resultIndex =>
    (resultWord_stack within port resultIndex stream highRemaining (by omega) stack).symm
  lowHighAddress := by
    intro lowIndex highIndex same
    have addresses := congrArg (fun bit : Fin 15 => bit.val)
        (addressBit_injective capacity same)
    change highRemaining + lowWidth - 1 - lowIndex.val = highIndex.val at addresses
    have lowWithin := lowIndex.isLt
    have highWithin := highIndex.isLt
    omega
  lowHighStack := by
    intro lowIndex stack
    refine Fin.cases ?_ (fun prefixIndex => ?_) stack
    · exact (point_address_disjoint capacity _ _).symm
    · exact (poolPrefixBit_address_ne capacity _ _).symm

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
