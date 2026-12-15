/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Digit
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector
import all Init.Data.BitVec.Lemmas

/-!
# Actual selector positions at every physical point capacity

The two original scan words provide the first available prefixIndex positions.
Only their genuine deficit uses the retained extra systems after the address
bank. All fifteen positions are distinct from the address and both stream
controls, including when the point capacity is zero. Cleanliness is an
explicit lookup-boundary condition and never deletes physical systems.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open MAU.Inversion.SharedEEA
open EncodedBit.WindowLookup

/-- Concatenate both complete original scan words without borrowing their conjunction. -/
def existingPoolBit (capacity : Nat) (index : Fin (poolWordWidth capacity)) :
    EncodedBit (Scanned.encoding capacity) :=
  if first : index.val < capacity.size + 1 then
    Scanned.addressBit capacity ⟨index.val, first⟩
  else
    Scanned.prefixBit capacity ⟨index.val - (capacity.size + 1), by
      have bounded := index.isLt
      unfold poolWordWidth at bounded
      change index.val - (capacity.size + 1) < capacity.size + 1
      omega⟩

lemma existingPoolBit_wire (capacity : Nat) (index : Fin (poolWordWidth capacity)) :
    (existingPoolBit capacity index).wire.val =
      (MAU.Inversion.SharedEEA.encoding capacity).width + index.val := by
  unfold existingPoolBit
  split
  · exact Scanned.addressBit_wire capacity _
  · rw [Scanned.prefixBit_wire]
    change (MAU.Inversion.SharedEEA.encoding capacity).width +
        (capacity.size + 1) + (index.val - (capacity.size + 1)) = _
    omega

lemma existingPoolBit_clean (capacity : Nat) (index : Fin (poolWordWidth capacity))
    (state : Frame.Raw capacity) (clean : Frame.CleanPool state) :
    (existingPoolBit capacity index).get state.1.1 = false := by
  have pool : state.1.1.2 = (0, (0, false)) := clean
  unfold existingPoolBit
  split
  · rw [Scanned.addressBit_get, pool]
    exact BitVec.getMsbD_zero
  · rw [Scanned.prefixBit_get, pool]
    exact BitVec.getMsbD_zero

lemma poolWord_end_before_frame (capacity : Nat) :
    (MAU.Inversion.SharedEEA.encoding capacity).width + poolWordWidth capacity <
      (Frame.encoding capacity).width := by
  change (MAU.Inversion.SharedEEA.encoding capacity).width + poolWordWidth capacity <
    ((MAU.Inversion.SharedEEA.encoding capacity).width +
      ((capacity.size + 1) + ((capacity.size + 1) + 1))) + capacity + 3
  unfold poolWordWidth
  omega

/-- Each actual selector prefix position uses an existing scan bit or a paid deficit bit. -/
def poolPrefixBit (capacity : Nat) (index : Fin 15) : EncodedBit (encoding capacity) :=
  if within : index.val < poolWordWidth capacity then
    pointBit capacity (Frame.scanBit capacity (existingPoolBit capacity ⟨index.val, within⟩))
  else
    extraBit capacity ⟨index.val - poolWordWidth capacity, by
      have bounded := index.isLt
      unfold extraWidth
      omega⟩

lemma poolPrefixBit_wire (capacity : Nat) (index : Fin 15) :
    (poolPrefixBit capacity index).wire.val =
      if index.val < poolWordWidth capacity then
        (MAU.Inversion.SharedEEA.encoding capacity).width + index.val
      else (Frame.encoding capacity).width + 15 + (index.val - poolWordWidth capacity) := by
  unfold poolPrefixBit
  split_ifs
  · rw [pointBit_wire, Frame.scanBit_wire, existingPoolBit_wire]
  · exact extraBit_wire capacity _

/-- Lookup starts with the actual scan pool and every actual added selector system clear. -/
def CleanSelectorPool {capacity : Nat} (state : Raw capacity) : Prop :=
  Frame.CleanPool state.1 ∧ state.2.2 = 0

lemma poolPrefixBit_clean (capacity : Nat) (index : Fin 15) (state : Raw capacity)
    (clean : CleanSelectorPool state) : (poolPrefixBit capacity index).get state = false := by
  unfold poolPrefixBit
  split
  · rw [pointBit_get, Frame.scanBit_get]
    exact existingPoolBit_clean capacity _ state.1 clean.1
  · rw [extraBit_get, clean.2]
    exact Nat.zero_testBit _

lemma poolPrefixBit_injective (capacity : Nat) :
    Function.Injective (fun index => (poolPrefixBit capacity index).wire) := by
  intro left right same
  apply Fin.ext
  have positions := congrArg Fin.val same
  rw [poolPrefixBit_wire, poolPrefixBit_wire] at positions
  have beforeFrame := poolWord_end_before_frame capacity
  split_ifs at positions <;> omega

lemma poolPrefixBit_address_ne (capacity : Nat) (prefixIndex : Fin 15) (address : Fin 15) :
    (poolPrefixBit capacity prefixIndex).wire ≠ (addressBit capacity address).wire := by
  intro same
  have positions := congrArg Fin.val same
  rw [poolPrefixBit_wire, addressBit_wire] at positions
  have beforeFrame := poolWord_end_before_frame capacity
  have addressBound := address.isLt
  split_ifs at positions <;> omega

lemma poolPrefixBit_stream_ne (capacity : Nat) (prefixIndex : Fin 15) (stream : Fin 2) :
    (poolPrefixBit capacity prefixIndex).wire ≠ (streamBit capacity stream).wire := by
  intro same
  have positions := congrArg Fin.val same
  rw [poolPrefixBit_wire, streamBit_wire] at positions
  have scannedWidth : (Scanned.encoding capacity).width =
      (MAU.Inversion.SharedEEA.encoding capacity).width + poolWordWidth capacity + 1 := by
    change (MAU.Inversion.SharedEEA.encoding capacity).width +
        ((capacity.size + 1) + ((capacity.size + 1) + 1)) = _
    unfold poolWordWidth
    omega
  have frameWidth : (Frame.encoding capacity).width =
      (Scanned.encoding capacity).width + capacity + 3 := rfl
  split_ifs at positions <;> omega

/-- The root is the independent stream control; only lower stack positions borrow prefix work. -/
def selectorStack (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (index : Fin (width + 1)) : EncodedBit (encoding capacity) :=
  Fin.cases (streamBit capacity stream)
    (fun bit => poolPrefixBit capacity ⟨bit.val, lt_of_lt_of_le bit.isLt bounded⟩) index

lemma selectorStack_injective (capacity : Nat) (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) :
    Function.Injective (fun index => (selectorStack capacity stream width bounded index).wire) := by
  intro left right same
  revert same
  refine Fin.cases ?_ (fun left => ?_) left
  · refine Fin.cases (fun _ => rfl) (fun right same => ?_) right
    exact False.elim (poolPrefixBit_stream_ne capacity _ stream same.symm)
  · refine Fin.cases (fun same => ?_) (fun right same => ?_) right
    · exact False.elim (poolPrefixBit_stream_ne capacity _ stream same)
    · have sameBits := poolPrefixBit_injective capacity same
      have sameValues := congrArg (fun bit : Fin 15 => bit.val) sameBits
      exact congrArg Fin.succ (Fin.ext sameValues)

/-- Actual lookup coordinates cover every capacity without a hidden scan-width assumption. -/
def selector (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    SelectorFrame (encoding capacity) width where
  address index := addressBit capacity ⟨index.val, lt_of_lt_of_le index.isLt bounded⟩
  stack := selectorStack capacity stream width bounded
  addressDistinct := by
    intro left right same
    exact Fin.ext (congrArg (fun bit : Fin 15 => bit.val) (addressBit_injective capacity same))
  stackDistinct := selectorStack_injective capacity stream width bounded
  separate := by
    intro addressIndex stackIndex same
    revert same
    refine Fin.cases ?_ (fun prefixIndex same => ?_) stackIndex
    · exact fun same => point_address_disjoint capacity _ _ same.symm
    · exact False.elim (poolPrefixBit_address_ne capacity _ _ same.symm)

lemma selector_root (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    (selector capacity stream width bounded).stack ⟨0, by omega⟩ =
      streamBit capacity stream := rfl

lemma selector_prefix_clean (capacity : Nat) (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (index : Fin width) (state : Raw capacity)
    (clean : CleanSelectorPool state) :
    ((selector capacity stream width bounded).stack index.succ).get state = false :=
  poolPrefixBit_clean capacity _ state clean

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
