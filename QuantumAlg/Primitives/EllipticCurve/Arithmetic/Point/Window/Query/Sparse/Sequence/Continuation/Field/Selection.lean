/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Runtime.Canonical

/-!
# The original selector and actual stored point-column field value

The complete address and original C/W controls determine selection;
changing numerical words or N does not change the requested row. The
same actual table Store supplies the canonical original field column.
These are data read laws, with no quantum action or execution premise.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve

/-- One selected finite-word sum, interpreted in the same original field. -/
def selectedFieldSum (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (column original : Fin (Nat.pow 2 capacity)) (selected : Bool) :
    ZMod (Arithmetic.Sparse.modulus params) :=
  if selected then
    (column.val : ZMod (Arithmetic.Sparse.modulus params)) +
      (original.val : ZMod (Arithmetic.Sparse.modulus params))
  else (original.val : ZMod (Arithmetic.Sparse.modulus params))

private lemma selection_controls_of_reads
    {first second firstFlags secondFlags : Frame.Controls}
    (firstRead : first = firstFlags) (secondRead : second = secondFlags)
    (sameControl : firstFlags.1 = secondFlags.1)
    (sameWork : firstFlags.2.2 = secondFlags.2.2) :
    (first.1, first.2.2) = (second.1, second.2.2) := by
  have middle : (firstFlags.1, firstFlags.2.2) = (secondFlags.1, secondFlags.2.2) :=
    congrArg₂ (fun control work : Bool => (control, work)) sameControl sameWork
  exact (congrArg (fun flags : Frame.Controls => (flags.1, flags.2.2)) firstRead).trans
    (middle.trans (congrArg (fun flags : Frame.Controls => (flags.1, flags.2.2)) secondRead).symm)

private lemma selected_bit_read_congr {Data : Type}
    {encoding : BinaryLabelEncoding Data} {rootBit observedBit : EncodedBit encoding}
    (same : rootBit = observedBit) (first second : Data)
    (read : observedBit.get first = observedBit.get second) :
    rootBit.get first = rootBit.get second := by
  cases same
  exact read

private lemma selector_table_read_congr {Data Result : Type}
    {encoding : BinaryLabelEncoding Data} {width : Nat}
    (lookup : SelectorFrame encoding width)
    (table : Bool → Fin (Nat.pow 2 width) → Result) (first second : Data)
    (top : (lookup.stack ⟨0, Nat.succ_pos width⟩).get first =
      (lookup.stack ⟨0, Nat.succ_pos width⟩).get second)
    (reads : ∀ index, (lookup.address index).get first =
      (lookup.address index).get second) :
    table (selectorCoordinates lookup first).1 (selectorCoordinates lookup first).2 =
      table (selectorCoordinates lookup second).1 (selectorCoordinates lookup second).2 := by
  have addressed := SelectorFrame.addressLabelAt_congr lookup first second reads
    width 0 (Nat.zero_add width) 0
    (Nat.le_of_eq (Nat.zero_add (Nat.pow 2 width)))
  exact congrArg₂ table top addressed

private lemma stream_bit_read_controls {capacity : Nat} (stream : Fin 2)
    (first second : Frame.Raw capacity) (address : Address)
    (controls : (first.2.1, first.2.2.2) = (second.2.1, second.2.2.2)) :
    (streamBit capacity stream).get (first, (address, 0)) =
      (streamBit capacity stream).get (second, (address, 0)) := by
  unfold streamBit
  split_ifs
  · have value := congrArg (fun pair : Bool × Bool => pair.1) controls
    simpa only [pointBit_get, Frame.pointControlBit_get] using value
  · have value := congrArg (fun pair : Bool × Bool => pair.2) controls
    simpa only [pointBit_get, Frame.workBit_get] using value

private lemma selector_shared_address_read {capacity width : Nat} (stream : Fin 2)
    (bounded : width ≤ 15) (first second : Frame.Raw capacity) (address : Address)
    (index : Fin width) :
    ((selector capacity stream width bounded).address index).get (first, (address, 0)) =
      ((selector capacity stream width bounded).address index).get (second, (address, 0)) := by
  let wire : Fin 15 := ⟨index.val, index.isLt.trans_le bounded⟩
  calc
    _ = address.val.testBit (14 - wire.val) :=
      addressBit_get capacity wire (first, (address, 0))
    _ = _ := (addressBit_get capacity wire (second, (address, 0))).symm

/-- Only the same original C/W and unchanged address determine this raw selected table word. -/
lemma raw_selected_word_control_work_eq {capacity : (Nat)}
    (stream : (Fin 2)) (highRemaining lowWidth : (Nat))
    (bounded : (Nat.le (Nat.add highRemaining lowWidth) 15))
    (table : (Bool → Fin (Nat.pow 2 (Nat.add highRemaining lowWidth)) →
        Fin (Nat.pow 2 capacity)))
    (first second : (Frame.Raw capacity)) (address : (Address))
    (controls : ((first.2.1, first.2.2.2) = (second.2.1, second.2.2.2))) :
    Query.selectedWord stream highRemaining lowWidth bounded table (first, (address, 0)) =
      Query.selectedWord stream highRemaining lowWidth bounded table (second, (address, 0)) := by
  let width : Nat := Nat.add highRemaining lowWidth
  let lookup : SelectorFrame (encoding capacity) width := selector capacity stream width bounded
  let firstRaw : Raw capacity := (first, (address, 0))
  let secondRaw : Raw capacity := (second, (address, 0))
  have observed := stream_bit_read_controls stream first second address controls
  have top := selected_bit_read_congr (Data := Raw capacity) (encoding := encoding capacity)
    (selector_root capacity stream width bounded) firstRaw secondRaw observed
  have addressReads : ∀ index : Fin width,
      (lookup.address index).get firstRaw = (lookup.address index).get secondRaw :=
    selector_shared_address_read stream bounded first second address
  have selected := @selector_table_read_congr (Raw capacity) (Fin (Nat.pow 2 capacity))
    (encoding capacity) width lookup table firstRaw secondRaw top addressReads
  exact selected

/-- Original C/W and address, independently of both numerical words and N, select the same word. -/
lemma seeded_selected_word_control_work_eq (modulus capacity : Nat)
    (within : modulus.size ≤ capacity) (stream : Fin 2) (highRemaining lowWidth : Nat)
    (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
    (table : Bool → Fin (Nat.pow 2 (Nat.add highRemaining lowWidth)) →
        Fin (Nat.pow 2 capacity))
    (firstX firstY secondX secondY : Fin (Nat.pow 2 capacity))
    (firstFlags secondFlags : Frame.Controls) (address : Address)
    (sameControl : firstFlags.1 = secondFlags.1)
    (sameWork : firstFlags.2.2 = secondFlags.2.2) :
    Query.selectedWord stream highRemaining lowWidth bounded table
        (seededQueryRaw modulus capacity within firstX firstY firstFlags address) =
      Query.selectedWord stream highRemaining lowWidth bounded table
        (seededQueryRaw modulus capacity within secondX secondY secondFlags address) := by
  have firstRead := Inversion.Normal.Readout.seeded_flags modulus capacity within
    firstX firstY firstFlags
  have secondRead := Inversion.Normal.Readout.seeded_flags modulus capacity within
    secondX secondY secondFlags
  have controls := selection_controls_of_reads firstRead secondRead sameControl sameWork
  exact raw_selected_word_control_work_eq stream highRemaining lowWidth bounded table
    (Inversion.Normal.Readout.seeded modulus capacity within firstX firstY firstFlags)
    (Inversion.Normal.Readout.seeded modulus capacity within secondX secondY secondFlags)
    address controls

/-- The actual complete selected source word casts to its same stored point-column field value. -/
lemma stored_selected_point_field_value {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} (curve : CurveSpec capacity)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (Nat.pow 2 (Nat.add (Nat.add highRemaining lowWidth) 1)))
    (point : ClassicalAlgorithms.EllipticCurve.Point curve) (store : Store ctx)
    (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
      curve table point store) (column : Fin 5) (stream : Fin 2)
    (bounded : Nat.le (Nat.add highRemaining lowWidth) 15) (initial : Raw capacity) :
    let lookup := selector capacity stream (Nat.add highRemaining lowWidth) bounded
    let coordinates := selectorCoordinates lookup initial
    ((Query.selectedWord stream highRemaining lowWidth bounded
        (RuntimeTable.tableValue (store.read (table.runtimeSource column))) initial).val :
          ZMod curve.field.modulus) =
      ClassicalRoutines.EllipticCurve.WindowTables.pointFiveColumns curve
        ((RuntimeTable.index coordinates.1 coordinates.2).val • point) column := by
  intro lookup coordinates
  let : NeZero curve.field.modulus := ⟨curve.curve.prime.ne_zero⟩
  change ((RuntimeTable.tableValue (store.read (table.runtimeSource column))
    coordinates.1 coordinates.2).val : ZMod curve.field.modulus) = _
  rw [table.runtimeTableValue_val curve point store values column]
  exact ZMod.natCast_zmod_val _

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
