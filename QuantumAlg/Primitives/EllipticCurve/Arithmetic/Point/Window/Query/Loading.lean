/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Parameters
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Unlookup
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Selector
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Enable
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports.Field
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame.Field
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Pool
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Cycle.Graph
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Cycle.Address
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Cycle.Circuit
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unitary.Split
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.SelectedAction
import all QuantumAlg.Components.Encoded.BitGates.Word.ConstantXor
import all QuantumAlg.Util.Nat.FixedWidth

/-!
# The actual field-width lookup on the complete seeded window

The original native lookup loads the table word into the existing zero A
field. Its exact source readouts establish the same-table graph, and actual
wire disjointness retains the arithmetic flags and selector prefixes. The
intrinsic seed width, queried field width and physical capacity are separate.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Query

noncomputable section

open EncodedBit EncodedBit.WindowLookup

variable {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
  (stream : Fin 2) (port : WordPort) (highRemaining lowWidth : Nat)
  (bounded : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ fieldWidth)

/-- The real lookup and measured feedback use the same top, high and reversed low positions. -/
lemma addressSplit :
    AddressSplit (selector capacity stream (highRemaining + lowWidth) bounded)
      (unlookup within stream port highRemaining lowWidth bounded fits).high
      (unlookup within stream port highRemaining lowWidth bounded fits).low where
  root := rfl
  highWires _ := rfl
  lowWires index := by
    have bound := index.isLt
    change (addressBit capacity ⟨highRemaining + index.rev.val, by omega⟩).wire =
      (addressBit capacity ⟨highRemaining + lowWidth - 1 - index.val, by omega⟩).wire
    apply congrArg (fun position : Fin 15 => (addressBit capacity position).wire)
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

/-- The table value at the actual original stream and complete address of this query. -/
def selectedWord
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ fieldWidth))
    (state : Raw capacity) : Fin (2 ^ fieldWidth) :=
  let lookup := selector capacity stream (highRemaining + lowWidth) bounded
  table ((lookup.stack ⟨0, by omega⟩).get state)
    (lookup.addressLabelAt (highRemaining + lowWidth) 0 (by omega) 0 (by omega) state)

/-- The full endpoint of the existing lookup step used by the actual query placement. -/
def loadedState
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ fieldWidth))
    (state : Raw capacity) : Raw capacity :=
  splitLookupStep (selector capacity stream (highRemaining + lowWidth) bounded)
    ((unlookup within stream port highRemaining lowWidth bounded fits).cycleTarget
      (selector capacity stream (highRemaining + lowWidth) bounded)
      (fun bit _ => resultWord_address within port bit _)
      (fun bit stack => resultWord_stack within port bit stream
        (highRemaining + lowWidth) bounded stack)) table state

variable (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ fieldWidth))

/-- Every actual observation outside the field result retains its complete original value. -/
lemma loadedState_observed (state : Raw capacity) (observed : EncodedBit (encoding capacity))
    (outside : ∀ index, ((resultWord within port).bit index).wire ≠ observed.wire) :
    observed.get (loadedState within stream port highRemaining lowWidth bounded fits table state) =
      observed.get state :=
  Word.xorConstantStep_get_observed_of_target_ne (resultWord within port) _ observed outside state

/-- Real zero-target loading gives the exact original split-table graph. -/
lemma loadedState_graph (state : Raw capacity)
    (zero : ∀ index, ((resultWord within port).bit index).get state = false) :
    (unlookup within stream port highRemaining lowWidth bounded fits).Graph (splitTable table)
      (loadedState within stream port highRemaining lowWidth bounded fits table state) :=
  UnlookupFrame.splitLookupStep_graph _ _
    (fun bit _ => resultWord_address within port bit _)
    (fun bit stack => resultWord_stack within port bit stream
      (highRemaining + lowWidth) bounded stack)
    (addressSplit within stream port highRemaining lowWidth bounded fits) table state zero

/-- The loaded field word is the actual selected table entry, not merely congruent modulo p. -/
lemma loadedState_value (state : Raw capacity)
    (zero : ∀ index, ((resultWord within port).bit index).get state = false) :
    port.fieldValue fieldWidth
        (loadedState within stream port highRemaining lowWidth bounded fits table state).1 =
      selectedWord stream highRemaining lowWidth bounded table state := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have actual := Word.xorConstantStep_get_target (resultWord within port)
    (selectedWord stream highRemaining lowWidth bounded table state) index
    (fun other different same => different (resultWord_distinct within port same)) state
  rw [zero, Bool.false_xor] at actual
  exact (resultWord_get within port index _).symm.trans actual

/-- The same real prefix region remains clean after this source-field XOR. -/
lemma loadedState_clean (prefixWidth : Nat) (prefixBound : prefixWidth ≤ 15)
    (state : Raw capacity)
    (clean : (selector capacity stream prefixWidth prefixBound).CleanFrom 0 state) :
    (selector capacity stream prefixWidth prefixBound).CleanFrom 0
      (loadedState within stream port highRemaining lowWidth bounded fits table state) := by
  intro index later
  exact (loadedState_observed within stream port highRemaining lowWidth bounded fits table state
    (selectorStack capacity stream prefixWidth prefixBound index.succ)
    (fun bit => resultWord_stack within port bit stream prefixWidth prefixBound index.succ)).trans
      (clean index later)

/-- Each arithmetic flag is separate from all real query-result positions. -/
lemma loadedState_arithmeticFlag (state : Raw capacity) (flag : Fin 3) :
    (arithmeticFlag capacity flag).get
        (loadedState within stream port highRemaining lowWidth bounded fits table state).1 =
      (arithmeticFlag capacity flag).get state.1 := by
  apply loadedState_observed within stream port highRemaining lowWidth bounded fits table state
    (pointBit capacity (arithmeticFlag capacity flag))
  intro index same
  apply WordPort.fieldBit_flag_disjoint within port index flag
  apply Fin.ext
  exact congrArg (fun wire : Fin (encoding capacity).width => wire.val) same

private lemma seeded_source_zero (modulus : Nat) (seedWithin : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (index : Fin fieldWidth) :
    ((resultWord within .work1).bit index).get
        (Inversion.Normal.Readout.seeded modulus capacity seedWithin input numerator flags,
          (address, 0)) = false := by
  rw [resultWord_get]
  change (Frame.Field.lowWord fieldWidth
    (Frame.work1 (Inversion.Normal.Readout.seeded modulus capacity seedWithin
      input numerator flags))).val.testBit index.val = false
  rw [Frame.Field.lowWord_testBit,
    Inversion.Normal.Readout.seeded_work1_zero, Fin.val_zero, Nat.zero_testBit]

/-- The same seed and actual zero extra systems provide the lookup's clean selector region. -/
lemma seeded_lookupClean (modulus : Nat) (seedWithin : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address) :
    (selector capacity stream (highRemaining + lowWidth) bounded).CleanFrom 0
      (Inversion.Normal.Readout.seeded modulus capacity seedWithin input numerator flags,
        (address, 0)) := by
  intro index _
  exact selector_prefix_clean capacity stream (highRemaining + lowWidth) bounded index _
    ⟨Inversion.Normal.Readout.seeded_cleanPool modulus capacity seedWithin input numerator flags,
      rfl⟩

/-- The real A=0 of that same seed produces the graph after the actual source lookup. -/
lemma seeded_loadedGraph (modulus : Nat) (seedWithin : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address) :
    (unlookup within stream .work1 highRemaining lowWidth bounded fits).Graph (splitTable table)
      (loadedState within stream .work1 highRemaining lowWidth bounded fits table
        (Inversion.Normal.Readout.seeded modulus capacity seedWithin input numerator flags,
          (address, 0))) :=
  loadedState_graph within stream .work1 highRemaining lowWidth bounded fits table _
    (seeded_source_zero within modulus seedWithin input numerator flags address)

/-- The seed's full zero A becomes precisely the original table's selected field word. -/
lemma seeded_loadedValue (modulus : Nat) (seedWithin : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address) :
    WordPort.work1.fieldValue fieldWidth
        (loadedState within stream .work1 highRemaining lowWidth bounded fits table
          (Inversion.Normal.Readout.seeded modulus capacity seedWithin input numerator flags,
            (address, 0))).1 =
      selectedWord stream highRemaining lowWidth bounded table
        (Inversion.Normal.Readout.seeded modulus capacity seedWithin input numerator flags,
          (address, 0)) :=
  loadedState_value within stream .work1 highRemaining lowWidth bounded fits table _
    (seeded_source_zero within modulus seedWithin input numerator flags address)

/-- No source-word overwrite changes the three real flags supplied by the seed. -/
lemma seeded_loadedFlags (modulus : Nat) (seedWithin : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (flag : Fin 3) :
    (arithmeticFlag capacity flag).get
      (loadedState within stream .work1 highRemaining lowWidth bounded fits table
        (Inversion.Normal.Readout.seeded modulus capacity seedWithin input numerator flags,
          (address, 0))).1 = false :=
  (loadedState_arithmeticFlag within stream .work1 highRemaining lowWidth bounded fits table _
    flag).trans (Inversion.Normal.Readout.seeded_arithmeticFlags modulus capacity seedWithin
      input numerator flags flag)

/-- Actual Enable preserves those loaded arithmetic flags even when its own E bit becomes true. -/
lemma seeded_enabledLoadedFlags (modulus : Nat) (seedWithin : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (flag : Fin 3) :
    (arithmeticFlag capacity flag).get
      (Enable.step capacity stream (highRemaining + lowWidth) bounded
        (loadedState within stream .work1 highRemaining lowWidth bounded fits table
          (Inversion.Normal.Readout.seeded modulus capacity seedWithin input numerator flags,
            (address, 0)))).1 = false := by
  have positive : 0 < capacity := lt_of_lt_of_le (Nat.two_pow_pos lowWidth) (fits.trans within)
  have separate : (Enable.outputBit capacity).wire ≠
      (pointBit capacity (arithmeticFlag capacity flag)).wire := by
    rw [← Call.Phase.Enable.window_flag capacity positive]
    intro same
    apply Call.Phase.Enable.arithmeticFlag_ne capacity positive flag
    apply Fin.ext
    exact congrArg (fun wire : Fin (encoding capacity).width => wire.val) same
  exact (Enable.step_other capacity stream (highRemaining + lowWidth) bounded
    (pointBit capacity (arithmeticFlag capacity flag)) separate _).trans
      (seeded_loadedFlags within stream highRemaining lowWidth bounded fits table modulus seedWithin
        input numerator flags address flag)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Query
