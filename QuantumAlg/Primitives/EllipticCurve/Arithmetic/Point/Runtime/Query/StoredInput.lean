/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Graph
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Conditions
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Seeded
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Values.Lookup

/-!
# Actual stored operands at the runtime ordinary-query boundary

The real column of the same TableValue Store supplies the canonical source.
The other complete word survives source loading, enable, and stream placement.
Its original full-word bound is needed only in the original whole-digit sector.
These facts derive the native addition conditions internally, without a new
source-bound, clean-workspace, table-graph, or operator-action certificate.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables

/-- The same complete seeded point and independently loaded runtime modulus. -/
def storedSeedInitial {w : Nat} (curve : CurveSpec w)
    (input numerator : Fin (2 ^ (w + 1))) (flags : Frame.Controls) (address : Window.Address) :
    RuntimeBank.Prefix w :=
  (RuntimeWorkspace.withModulus w curve.field.extendedWord,
    (Inversion.Normal.Readout.seeded curve.field.modulus (w + 1)
      (Nat.size_le.mpr curve.field.extendedWord.isLt) input numerator flags, (address, 0)))

/-- The literal source read used by the current query occurrence at the supplied Store. -/
def storedColumn {ctx : RuntimeCtx .quantum} {w highRemaining lowWidth : Nat}
    (frame : TableFrame ctx w (Nat.pow 2 (Nat.succ (Nat.add highRemaining lowWidth))))
    (store : Store ctx) (occurrence : Fin 6) :
    Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w) :=
  RuntimeTable.tableValue
    (store.read
      (.storage (frame.arrays.column (Window.QueryColumns.column occurrence)).toCStorageRef))

/-- The complete ordinary-query output computed from the literal current stored column. -/
def storedOutput {ctx : RuntimeCtx .quantum} {w : Nat} (positive : Nat.lt 0 w)
    (stream : Fin 2) (highRemaining lowWidth : Nat)
    (bounded : Nat.le (Nat.add highRemaining lowWidth) 15) (fits : Nat.le (2 ^ lowWidth) w)
    (frame : TableFrame ctx w (Nat.pow 2 (Nat.succ (Nat.add highRemaining lowWidth))))
    (store : Store ctx) (occurrence : Fin 6) (initial : RuntimeBank.Prefix w) :
    RuntimeBank.Prefix w :=
  ordinaryOutput w positive stream highRemaining lowWidth bounded fits occurrence
    (storedColumn frame store occurrence) initial

private lemma numericInput_flag {w : Nat} (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (state : RuntimeBank.Prefix w) :
    (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get
      (ordinaryNumericInput stream width bounded state).2.1 =
      (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get
        (Window.Enable.step (w + 1) stream width bounded state.2).1 := by
  unfold ordinaryNumericInput
  rw [streamPlacement_grouping, Window.streamPlacement_grouping]
  split_ifs <;> rfl

variable {ctx : RuntimeCtx .quantum} {w : Nat}
  (stream : Fin 2) (highRemaining lowWidth : Nat)
  (bounded : Nat.le (Nat.add highRemaining lowWidth) 15) (fits : Nat.le (2 ^ lowWidth) w)

/-- The actual selected control is precisely the original whole-digit predicate. -/
lemma storedSeededNumericInput_enabled (curve : CurveSpec w)
    (input numerator : Fin (2 ^ (w + 1))) (flags : Frame.Controls) (address : Window.Address)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w)) :
    (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get
      (ordinaryNumericInput stream (highRemaining + lowWidth) bounded
        (loadedState w stream .work1 highRemaining lowWidth bounded fits table
          (storedSeedInitial curve input numerator flags address))).2.1 =
      Window.Control.digitEnabled (w + 1) stream (highRemaining + lowWidth) bounded
        (storedSeedInitial curve input numerator flags address).2 := by
  rw [numericInput_flag, loadedState_eq]
  exact Window.Query.seeded_enabledLoaded_enable (Nat.le_succ w) stream
    highRemaining lowWidth bounded fits table curve.field.modulus
    (Nat.size_le.mpr curve.field.extendedWord.isLt) input numerator flags address

variable (frame : TableFrame ctx w (2 ^ (highRemaining + lowWidth + 1)))
  (curve : CurveSpec w) (occurrence : Fin 6) (store : Store ctx)
  (point : ClassicalAlgorithms.EllipticCurve.Point curve)
  (tableValues : TableFrame.TableValue curve frame point store)
  (input numerator : Fin (2 ^ (w + 1))) (flags : Frame.Controls) (address : Window.Address)

include tableValues in
/-- The source bound follows from the actual row of the same current Store, at every address. -/
lemma storedSeededNumericInput_sourceBound :
    ((Window.QueryColumns.assignment occurrence).source.fieldValue w
      (ordinaryNumericInput stream (highRemaining + lowWidth) bounded
        (loadedState w stream .work1 highRemaining lowWidth bounded fits
          (storedColumn frame store occurrence)
          (storedSeedInitial curve input numerator flags address))).2.1).val <
      curve.field.modulus := by
  rw [Window.QueryColumns.assignment_source]
  change (Frame.Field.lowWord w (WordPort.work1.value _)).val < _
  rw [ordinaryNumericInput_word, loadedState_eq]
  change (WordPort.work1.fieldValue w
    (Window.Query.loadedState (Nat.le_succ w) stream .work1 highRemaining lowWidth
      bounded fits (storedColumn frame store occurrence)
      (Inversion.Normal.Readout.seeded curve.field.modulus (w + 1)
        (Nat.size_le.mpr curve.field.extendedWord.isLt) input numerator flags,
          (address, 0))).1).val < _
  rw [Window.Query.seeded_loadedValue (Nat.le_succ w) stream highRemaining lowWidth
    bounded fits (storedColumn frame store occurrence) curve.field.modulus
    (Nat.size_le.mpr curve.field.extendedWord.isLt) input numerator flags address]
  exact tableValues.runtimeTable_canonical (Window.QueryColumns.column occurrence) _ _

variable (activeBound :
  Window.Control.digitEnabled (w + 1) stream (highRemaining + lowWidth) bounded
      (storedSeedInitial curve input numerator flags address).2 = true →
    ((Window.QueryColumns.assignment occurrence).target.value
      (storedSeedInitial curve input numerator flags address).2.1).val < curve.field.modulus)

private lemma bounded_target_read (bits : Nat) (port : WordPort) (raw : Frame.Raw (bits + 1))
    (initial : Fin (2 ^ (bits + 1))) {modulus : Nat}
    (matchRead : port.value raw = initial) (bounded : initial.val < modulus) :
    (port.fieldValue bits raw).val < modulus := by
  change ((BitVec.equivFin.symm (port.value raw)).setWidth bits).toNat < _
  rw [matchRead, BitVec.toNat_setWidth]
  exact lt_of_le_of_lt (Nat.mod_le _ _) bounded

include tableValues activeBound in
/-- Existing actual table values and the original active full-target bound supply both native
operand bounds. No source bound or selected-input arithmetic certificate is an input. -/
lemma storedSeededNumericInput_admitted :
    let actualInput := ordinaryNumericInput stream (highRemaining + lowWidth) bounded
      (loadedState w stream .work1 highRemaining lowWidth bounded fits
        (storedColumn frame store occurrence)
        (storedSeedInitial curve input numerator flags address))
    (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get actualInput.2.1 = true →
      ((Window.QueryColumns.assignment occurrence).source.fieldValue w actualInput.2.1).val <
        curve.field.modulus ∧
      ((Window.QueryColumns.assignment occurrence).target.fieldValue w actualInput.2.1).val <
        curve.field.modulus := by
  intro actualInput selected
  have digit := storedSeededNumericInput_enabled stream highRemaining lowWidth bounded fits
    curve input numerator flags address (storedColumn frame store occurrence)
  have wholeBound := activeBound (digit.symm.trans selected)
  refine ⟨storedSeededNumericInput_sourceBound stream highRemaining lowWidth bounded fits
    frame curve occurrence store point tableValues input numerator flags address, ?_⟩
  have same := loadedNumericInput_target_word stream highRemaining lowWidth bounded fits occurrence
    (storedColumn frame store occurrence) (storedSeedInitial curve input numerator flags address)
  exact bounded_target_read w (Window.QueryColumns.assignment occurrence).target
    actualInput.2.1 _ same wholeBound

include tableValues activeBound in
/-- The actual stored-table ordinary query supplies its own graph from its genuine input.
Only the original active full-target bound remains, with no new loaded or graph premise. -/
lemma storedSeededOrdinaryBody_graph (positive : Nat.lt 0 w) (ordinary : occurrence.val ≠ 3) :
    ((Window.unlookup (Nat.le_succ w) stream .work1 highRemaining lowWidth bounded fits).prepend
      (RuntimeWorkspace.encoding w)).Graph (splitTable (storedColumn frame store occurrence))
        (runtimeQueryBodyStep w positive stream (highRemaining + lowWidth) bounded occurrence
          (loadedState w stream .work1 highRemaining lowWidth bounded fits
            (storedColumn frame store occurrence)
            (storedSeedInitial curve input numerator flags address))) :=
  seededOrdinaryBody_graph positive stream highRemaining lowWidth bounded fits occurrence
    ordinary curve.field (Nat.size_le.mpr curve.field.extendedWord.isLt)
    input numerator flags address (storedColumn frame store occurrence)
    (storedSeededNumericInput_admitted stream highRemaining lowWidth bounded fits
      frame curve occurrence store point tableValues input numerator flags address activeBound)

include tableValues activeBound in
/-- The same stored operands supply all three label conditions of the actual measured query. -/
lemma storedSeededQuery_conditions (positive : Nat.lt 0 w) (ordinary : occurrence.val ≠ 3) :
    LabelConditions positive stream highRemaining lowWidth bounded fits occurrence
      (storedColumn frame store occurrence)
      (storedSeedInitial curve input numerator flags address) := by
  refine ⟨?_, ?_, ?_⟩
  · exact seeded_lookupClean w stream highRemaining lowWidth bounded curve.field.modulus
      (Nat.size_le.mpr curve.field.extendedWord.isLt) input numerator flags address
      (RuntimeWorkspace.withModulus w curve.field.extendedWord)
  · exact storedSeededOrdinaryBody_graph stream highRemaining lowWidth bounded fits frame curve
      occurrence store point tableValues input numerator flags address activeBound positive ordinary
  · exact seededOrdinaryBody_unlookupClean positive stream highRemaining lowWidth bounded fits
      occurrence ordinary curve.field.modulus (Nat.size_le.mpr curve.field.extendedWord.isLt)
      input numerator flags address (RuntimeWorkspace.withModulus w curve.field.extendedWord)
      (storedColumn frame store occurrence)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
