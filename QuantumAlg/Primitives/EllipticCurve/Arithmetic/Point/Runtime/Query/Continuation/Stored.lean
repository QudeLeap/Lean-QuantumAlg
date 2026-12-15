/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Continuation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Workspace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.StoredInput

/-!
# The stored input of the second ordinary query

The first output is computed from the horizontal column. It supplies the
vertical query without a new seed. Its complete target word and retained
selector determine the second addition bounds, and the first body's
workspace restoration supplies the second body's loaded workspace.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables

variable {w : Nat} (positive : 0 < w) (stream : Fin 2) (highRemaining lowWidth : Nat)
  (bounded : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ w)

/-- The first query output from the horizontal column and initial point label. -/
def storedFirstOutput {ctx : RuntimeCtx .quantum}
    (frame : TableFrame ctx w (2 ^ (highRemaining + lowWidth + 1))) (curve : CurveSpec w)
    (store : Store ctx) (input numerator : Fin (2 ^ (w + 1))) (flags : Frame.Controls)
    (address : Window.Address) : RuntimeBank.Prefix w :=
  ordinaryOutput w positive stream highRemaining lowWidth bounded fits 0
    (storedColumn (w := w) (highRemaining := highRemaining) (lowWidth := lowWidth) frame store 0)
    (storedSeedInitial curve input numerator flags address)

variable {ctx : RuntimeCtx .quantum}
  (frame : TableFrame ctx w (2 ^ (highRemaining + lowWidth + 1))) (curve : CurveSpec w)
  (store : Store ctx) (point : ClassicalAlgorithms.EllipticCurve.Point curve)
  (tableValues : TableFrame.TableValue curve frame point store)
  (input numerator : Fin (2 ^ (w + 1))) (flags : Frame.Controls) (address : Window.Address)

private lemma first_clean : Window.CleanSelectorPool (storedFirstOutput (w := w) positive stream
  highRemaining lowWidth bounded fits frame curve store input numerator flags address).2 :=
  ordinaryOutput_cleanSelector w positive stream highRemaining lowWidth bounded fits 0
    (by decide) (storedColumn (w := w) (highRemaining := highRemaining) (lowWidth := lowWidth)
      frame store 0) (storedSeedInitial (w := w) curve input numerator flags address)
    ⟨Inversion.Normal.Readout.seeded_cleanPool curve.field.modulus (w + 1)
      (Nat.size_le.mpr curve.field.extendedWord.isLt) input numerator flags, rfl⟩

/-- The vertical query reads the complete input numerator after the horizontal query. -/
lemma storedSecond_target_word :
    (Window.QueryColumns.assignment 1).target.value
      (ordinaryNumericInput stream (highRemaining + lowWidth) bounded
        (loadedState w stream .work1 highRemaining lowWidth bounded fits (storedColumn (w := w)
          (highRemaining := highRemaining) (lowWidth := lowWidth) frame store 1)
          (storedFirstOutput (w := w) positive stream highRemaining lowWidth bounded fits frame
          curve store input numerator flags address))).2.1 =
      (Window.QueryColumns.assignment 1).target.value (storedSeedInitial (w := w) curve input
        numerator flags address).2.1 := by
  rw [loadedNumericInput_target_word]
  exact ordinaryOutput_multiplier_word positive stream highRemaining lowWidth bounded fits
    0 (by decide) (storedColumn (w := w) (highRemaining := highRemaining) (lowWidth := lowWidth)
      frame store 0) (storedSeedInitial (w := w) curve input numerator flags address)

/-- The second query's selected control is the input whole digit. -/
lemma storedSecond_enabled :
    (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get
      (ordinaryNumericInput stream (highRemaining + lowWidth) bounded
        (loadedState w stream .work1 highRemaining lowWidth bounded fits (storedColumn (w := w)
          (highRemaining := highRemaining) (lowWidth := lowWidth) frame store 1)
          (storedFirstOutput (w := w) positive stream highRemaining lowWidth bounded fits frame
          curve store input numerator flags address))).2.1 =
      Window.Control.digitEnabled (w + 1) stream (highRemaining + lowWidth) bounded
        (storedSeedInitial (w := w) curve input numerator flags address).2 :=
  (cleanNumericInput_enabled stream highRemaining lowWidth bounded fits (storedColumn (w := w)
    (highRemaining := highRemaining) (lowWidth := lowWidth) frame store 1)
    (storedFirstOutput (w := w) positive stream highRemaining lowWidth bounded fits
      frame curve store input numerator flags address)
    (first_clean positive stream highRemaining lowWidth bounded fits frame curve store
      input numerator flags address)).trans
    (ordinaryOutput_digitEnabled w positive stream highRemaining lowWidth bounded fits
      0 (by decide) (storedColumn (w := w) (highRemaining := highRemaining) (lowWidth := lowWidth)
        frame store 0) (storedSeedInitial (w := w) curve input numerator flags address))

/-- The second unlookup uses the same clean selector region, without an arithmetic bound. -/
lemma storedSecond_unlookupClean :
    ((Window.unlookup (Nat.le_succ w) stream .work1 highRemaining lowWidth bounded fits).prepend
      (RuntimeWorkspace.encoding w)).high.CleanFrom 0
      (runtimeQueryBodyStep w positive stream (highRemaining + lowWidth) bounded 1
        (loadedState w stream .work1 highRemaining lowWidth bounded fits (storedColumn (w := w)
          (highRemaining := highRemaining) (lowWidth := lowWidth) frame store 1)
          (storedFirstOutput (w := w) positive stream highRemaining lowWidth bounded fits frame
          curve store input numerator flags address))) := by
  let loaded := loadedState w stream .work1 highRemaining lowWidth bounded fits
    (storedColumn (w := w) (highRemaining := highRemaining) (lowWidth := lowWidth) frame store 1)
    (storedFirstOutput (w := w) positive stream highRemaining lowWidth bounded fits frame curve
    store input numerator flags address)
  let after := runtimeQueryBodyStep w positive stream (highRemaining + lowWidth) bounded 1 loaded
  have loadedClean : Window.CleanSelectorPool loaded.2 :=
    cleanSelector_of_metadata_eq loaded (storedFirstOutput (w := w) positive stream highRemaining
      lowWidth bounded fits frame curve store input numerator flags address)
      (loadedState_metadata w stream .work1 highRemaining lowWidth bounded fits
        (storedColumn (w := w) (highRemaining := highRemaining)
          (lowWidth := lowWidth) frame store 1)
        (storedFirstOutput (w := w) positive stream highRemaining lowWidth bounded fits frame
        curve store input numerator flags address))
      (first_clean positive stream highRemaining lowWidth bounded fits frame curve store
        input numerator flags address)
  have afterClean : Window.CleanSelectorPool after.2 :=
    cleanSelector_of_metadata_eq after loaded
      (ordinaryBody_metadata w positive stream (highRemaining + lowWidth) bounded
        1 (by decide) loaded) loadedClean
  intro index _
  exact Window.selector_prefix_clean (w + 1) stream highRemaining (by omega)
    index after.2 afterClean

include tableValues in
/-- First-query clearing and the vertical Store column give the next source bound. -/
lemma storedSecond_source_bound :
    ((Window.QueryColumns.assignment 1).source.fieldValue w
      (ordinaryNumericInput stream (highRemaining + lowWidth) bounded
        (loadedState w stream .work1 highRemaining lowWidth bounded fits (storedColumn (w := w)
          (highRemaining := highRemaining) (lowWidth := lowWidth) frame store 1)
          (storedFirstOutput (w := w) positive stream highRemaining lowWidth bounded fits frame
          curve store input numerator flags address))).2.1).val <
      curve.field.modulus := by
  rw [Window.QueryColumns.assignment_source]
  change (Frame.Field.lowWord w (WordPort.work1.value _)).val < _
  rw [ordinaryNumericInput_word, loadedState_eq]
  change (WordPort.work1.fieldValue w
    (Window.Query.loadedState (Nat.le_succ w) stream .work1 highRemaining lowWidth
      bounded fits (storedColumn (w := w) (highRemaining := highRemaining) (lowWidth := lowWidth)
        frame store 1) (storedFirstOutput (w := w) positive stream highRemaining lowWidth bounded
        fits frame curve store input numerator flags address).2).1).val < _
  rw [Window.Query.loadedState_value (Nat.le_succ w) stream .work1 highRemaining lowWidth
    bounded fits (storedColumn (w := w) (highRemaining := highRemaining) (lowWidth := lowWidth)
      frame store 1) (storedFirstOutput (w := w) positive stream highRemaining lowWidth bounded
      fits frame curve store input numerator flags address).2
    (ordinaryOutput_source_zero positive stream highRemaining lowWidth bounded fits
      0 (storedColumn (w := w) (highRemaining := highRemaining) (lowWidth := lowWidth) frame store
        0) (storedSeedInitial (w := w) curve input numerator flags address))]
  exact tableValues.runtimeTable_canonical (Window.QueryColumns.column 1) _ _

variable (secondBound :
  Window.Control.digitEnabled (w + 1) stream (highRemaining + lowWidth) bounded (storedSeedInitial
    (w := w) curve input numerator flags address).2 = true →
    ((Window.QueryColumns.assignment 1).target.value (storedSeedInitial (w := w) curve input
      numerator flags address).2.1).val < curve.field.modulus)

include tableValues secondBound in
/-- The continuing input supplies its selected arithmetic bounds from the input target. -/
lemma storedSecond_admitted :
    let selectedInput := ordinaryNumericInput stream (highRemaining + lowWidth) bounded
      (loadedState w stream .work1 highRemaining lowWidth bounded fits (storedColumn (w := w)
        (highRemaining := highRemaining) (lowWidth := lowWidth) frame store 1) (storedFirstOutput
        (w := w) positive stream highRemaining lowWidth bounded fits frame curve store input
        numerator flags address))
    (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get selectedInput.2.1 = true →
      ((Window.QueryColumns.assignment 1).source.fieldValue w selectedInput.2.1).val <
        curve.field.modulus ∧
      ((Window.QueryColumns.assignment 1).target.fieldValue w selectedInput.2.1).val <
        curve.field.modulus := by
  intro selectedInput selected
  have digit := storedSecond_enabled positive stream highRemaining lowWidth bounded fits
    frame curve store input numerator flags address
  have wholeBound := secondBound (digit.symm.trans selected)
  refine ⟨storedSecond_source_bound positive stream highRemaining lowWidth bounded fits
    frame curve store point tableValues input numerator flags address, ?_⟩
  exact bounded_target_read w (Window.QueryColumns.assignment 1).target selectedInput.2.1 _
    (storedSecond_target_word positive stream highRemaining lowWidth bounded fits frame
      curve store input numerator flags address) wholeBound

variable (firstBound :
  Window.Control.digitEnabled (w + 1) stream (highRemaining + lowWidth) bounded (storedSeedInitial
    (w := w) curve input numerator flags address).2 = true →
    ((Window.QueryColumns.assignment 0).target.value (storedSeedInitial (w := w) curve input
      numerator flags address).2.1).val < curve.field.modulus)

include tableValues firstBound in
/-- The first query restores the complete loaded workspace for its continuing consumer. -/
lemma storedFirst_workspace :
    (storedFirstOutput (w := w) positive stream highRemaining lowWidth bounded fits frame curve
      store input numerator flags address).1 = RuntimeWorkspace.withModulus w
      curve.field.extendedWord := by
  unfold storedFirstOutput ordinaryOutput
  rw [resultSetConstant_eq]
  have same := ordinaryBodyStep_workspace positive stream (highRemaining + lowWidth) bounded
    0 (by decide) curve.field
    (loadedState w stream .work1 highRemaining lowWidth bounded fits
      (storedColumn (w := w) (highRemaining := highRemaining) (lowWidth := lowWidth) frame store
        0) (storedSeedInitial (w := w) curve input numerator flags address))
    (loadedNumericInput_workspace stream highRemaining lowWidth bounded fits
      (storedColumn (w := w) (highRemaining := highRemaining) (lowWidth := lowWidth) frame store
        0) (storedSeedInitial (w := w) curve input numerator flags address))
    (storedSeededNumericInput_admitted stream highRemaining lowWidth bounded fits
      frame curve 0 store point tableValues input numerator flags address firstBound)
  exact same.trans
    (loadedState_workspace w stream .work1 highRemaining lowWidth bounded fits
      (storedColumn (w := w) (highRemaining := highRemaining) (lowWidth := lowWidth) frame store
        0) (storedSeedInitial (w := w) curve input numerator flags address))

include tableValues firstBound secondBound in
/-- The second body retains the vertical graph on the first query's output.
Both active complete-target bounds remain; the graph and arithmetic conditions are derived. -/
lemma storedSecond_graph :
    ((Window.unlookup (Nat.le_succ w) stream .work1 highRemaining lowWidth bounded fits).prepend
      (RuntimeWorkspace.encoding w)).Graph
      (splitTable (storedColumn (w := w) (highRemaining := highRemaining)
        (lowWidth := lowWidth) frame store 1))
      (runtimeQueryBodyStep w positive stream (highRemaining + lowWidth) bounded 1
        (loadedState w stream .work1 highRemaining lowWidth bounded fits (storedColumn (w := w)
          (highRemaining := highRemaining) (lowWidth := lowWidth) frame store 1)
          (storedFirstOutput (w := w) positive stream highRemaining lowWidth bounded fits frame
          curve store input numerator flags address))) := by
  have workspace :
      (ordinaryNumericInput stream (highRemaining + lowWidth) bounded
        (loadedState w stream .work1 highRemaining lowWidth bounded fits (storedColumn (w := w)
          (highRemaining := highRemaining) (lowWidth := lowWidth) frame store 1)
          (storedFirstOutput (w := w) positive stream highRemaining lowWidth bounded fits frame
          curve store input numerator flags address))).1 =
      RuntimeWorkspace.withModulus w curve.field.extendedWord :=
    (loadedNumericInput_workspace stream highRemaining lowWidth bounded fits
      (storedColumn (w := w) (highRemaining := highRemaining) (lowWidth := lowWidth) frame store 1)
      (storedFirstOutput
      (w := w) positive stream highRemaining lowWidth bounded fits frame curve store input
      numerator flags address)).trans
      (storedFirst_workspace positive stream highRemaining lowWidth bounded fits frame curve
        store point tableValues input numerator flags address firstBound)
  apply ordinaryBodyStep_graph positive stream highRemaining lowWidth bounded fits
    1 (by decide) curve.field _ workspace
    (storedSecond_admitted positive stream highRemaining lowWidth bounded fits frame curve
      store point tableValues input numerator flags address secondBound) (splitTable (storedColumn
        (w := w) (highRemaining := highRemaining) (lowWidth := lowWidth) frame store 1))
  rw [loadedState_eq]
  apply (UnlookupFrame.prepend_graph (RuntimeWorkspace.encoding w) _ _ _).mpr
  exact Window.Query.loadedState_graph (Nat.le_succ w) stream .work1
    highRemaining lowWidth bounded fits (storedColumn (w := w) (highRemaining := highRemaining)
      (lowWidth := lowWidth) frame store 1) (storedFirstOutput (w := w) positive stream
      highRemaining lowWidth bounded fits frame curve store input numerator flags address).2
    (ordinaryOutput_source_zero positive stream highRemaining lowWidth bounded fits
      0 (storedColumn (w := w) (highRemaining := highRemaining) (lowWidth := lowWidth) frame store
        0) (storedSeedInitial (w := w) curve input numerator flags address))

include tableValues firstBound secondBound in
/-- The original stored operands supply the second query's three label conditions.
Its input is the complete first output, with no second initialization. -/
lemma storedSecondQuery_conditions :
    LabelConditions positive stream highRemaining lowWidth bounded fits 1
      (storedColumn frame store 1)
      (storedFirstOutput positive stream highRemaining lowWidth bounded fits frame curve store
        input numerator flags address) := by
  exact @LabelConditions.mk w positive stream highRemaining lowWidth bounded fits 1
    (storedColumn (w := w) (highRemaining := highRemaining) (lowWidth := lowWidth) frame store 1)
    (storedFirstOutput positive stream highRemaining lowWidth bounded fits frame curve store
      input numerator flags address)
    (by
      intro index _
      exact Window.selector_prefix_clean (w + 1) stream (highRemaining + lowWidth) bounded
        index (storedFirstOutput positive stream highRemaining lowWidth bounded fits frame curve
          store input numerator flags address).2
        (first_clean positive stream highRemaining lowWidth bounded fits frame curve store
          input numerator flags address))
    (storedSecond_graph positive stream highRemaining lowWidth bounded fits frame curve
      store point tableValues input numerator flags address
      (secondBound := secondBound) (firstBound := firstBound))
    (storedSecond_unlookupClean positive stream highRemaining lowWidth bounded fits frame
      curve store input numerator flags address)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
