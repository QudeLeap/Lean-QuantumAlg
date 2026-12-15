/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Frame.Prefix.Action
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Parameters
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Loading
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber.Set

/-!
# Complete lookup labels on the runtime workspace and window

The field-width target is the same existing word shifted past the runtime
workspace. Its full label action, table graph and selector cleanliness are
the original window facts with the entire workspace retained.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

variable (w : Nat) (stream : Fin 2) (port : WordPort) (highRemaining lowWidth : Nat)
  (bounded : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ w)

/-- The exact split-lookup label action on the existing shifted field word. -/
def loadedState
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (state : RuntimeBank.Prefix w) : RuntimeBank.Prefix w :=
  splitLookupStep
    ((Window.selector (w + 1) stream (highRemaining + lowWidth) bounded).prepend
      (RuntimeWorkspace.encoding w))
    (((Window.unlookup (Nat.le_succ w) stream port highRemaining lowWidth bounded fits).cycleTarget
      (Window.selector (w + 1) stream (highRemaining + lowWidth) bounded)
      (fun bit _ => Window.resultWord_address (Nat.le_succ w) port bit _)
      (fun bit stack => Window.resultWord_stack (Nat.le_succ w) port bit stream
        (highRemaining + lowWidth) bounded stack)).prepend (RuntimeWorkspace.encoding w))
    table state

variable (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))

/-- The runtime lookup is the original complete window action beside an unchanged workspace. -/
lemma loadedState_eq (state : RuntimeBank.Prefix w) :
    loadedState w stream port highRemaining lowWidth bounded fits table state =
      (state.1, Window.Query.loadedState (Nat.le_succ w) stream port
        highRemaining lowWidth bounded fits table state.2) :=
  splitLookupStep_prepend (RuntimeWorkspace.encoding w) _ _ table state

/-- The real query placement supplies precisely this full-label lookup action. -/
lemma queryPlacement_lookupStep {ctx : RuntimeCtx .quantum}
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (output : Fin w → CWriteRef ctx (.finite 2)) (mask : CWriteRef ctx (.bits w))
    (parity : Fin (2 ^ lowWidth) → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (state : RuntimeBank.Prefix w) :
    let placed := queryPlacement w stream port highRemaining lowWidth bounded fits
      sameWires output mask parity temporary
    splitLookupStep placed.lookup
        (placed.frame.cycleTarget placed.lookup placed.outsideAddress placed.outsideStack)
        table state =
      loadedState w stream port highRemaining lowWidth bounded fits table state := by
  rfl

/-- Every workspace value, including the stored quantum modulus, survives the lookup unchanged. -/
lemma loadedState_workspace (state : RuntimeBank.Prefix w) :
    (loadedState w stream port highRemaining lowWidth bounded fits table state).1 = state.1 := by
  have actual := congrArg (fun label : RuntimeBank.Prefix w => label.1)
    (loadedState_eq w stream port highRemaining lowWidth bounded fits table state)
  exact actual

/-- All three actual arithmetic flags retain their original values. -/
lemma loadedState_arithmeticFlag (state : RuntimeBank.Prefix w) (flag : Fin 3) :
    (arithmeticFlag (w + 1) flag).get
        (loadedState w stream port highRemaining lowWidth bounded fits table state).2.1 =
      (arithmeticFlag (w + 1) flag).get state.2.1 := by
  rw [loadedState_eq]
  exact Window.Query.loadedState_arithmeticFlag (Nat.le_succ w) stream port
    highRemaining lowWidth bounded fits table state.2 flag

/-- The original seeded selector is clean with every value of the retained runtime workspace. -/
lemma seeded_lookupClean (modulus : Nat) (seedWithin : modulus.size ≤ w + 1)
    (input numerator : Fin (2 ^ (w + 1))) (flags : Frame.Controls)
    (address : Window.Address) (workspace : RuntimeWorkspace.Data w) :
    ((Window.selector (w + 1) stream (highRemaining + lowWidth) bounded).prepend
      (RuntimeWorkspace.encoding w)).CleanFrom 0
      (workspace, (Inversion.Normal.Readout.seeded modulus (w + 1) seedWithin
        input numerator flags, (address, 0))) :=
  Window.Query.seeded_lookupClean (capacity := w + 1) stream highRemaining lowWidth bounded
    modulus seedWithin input numerator flags address

/-- Loading the same seed gives the original table graph without restricting the workspace. -/
lemma seeded_loadedGraph (modulus : Nat) (seedWithin : modulus.size ≤ w + 1)
    (input numerator : Fin (2 ^ (w + 1))) (flags : Frame.Controls)
    (address : Window.Address) (workspace : RuntimeWorkspace.Data w) :
    ((Window.unlookup (Nat.le_succ w) stream .work1 highRemaining lowWidth bounded fits).prepend
      (RuntimeWorkspace.encoding w)).Graph (splitTable table)
      (loadedState w stream .work1 highRemaining lowWidth bounded fits table
        (workspace, (Inversion.Normal.Readout.seeded modulus (w + 1) seedWithin
          input numerator flags, (address, 0)))) := by
  rw [loadedState_eq]
  apply (UnlookupFrame.prepend_graph (RuntimeWorkspace.encoding w) _ _ _).mpr
  exact Window.Query.seeded_loadedGraph (Nat.le_succ w) stream highRemaining lowWidth bounded fits
    table modulus seedWithin input numerator flags address

/-- Naming every field measurement outcome keeps the entire workspace and original window label. -/
lemma resultSetConstant_eq (value : Fin (2 ^ w)) (state : RuntimeBank.Prefix w) :
    resultSetConstant
        ((Window.unlookup (Nat.le_succ w) stream port highRemaining lowWidth bounded fits).prepend
          (RuntimeWorkspace.encoding w)).result value state =
      (state.1, resultSetConstant (Window.resultWord (Nat.le_succ w) port) value state.2) :=
  UnlookupFrame.prepend_resultSetConstant (RuntimeWorkspace.encoding w) _ value state

/-- Clearing the loaded source field restores the complete label when that field began at zero. -/
lemma loadedState_resultClear (state : RuntimeBank.Prefix w)
    (zero : ∀ index, ((Window.resultWord (Nat.le_succ w) port).bit index).get state.2 = false) :
    resultSetConstant
        ((Window.unlookup (Nat.le_succ w) stream port highRemaining lowWidth bounded fits).prepend
          (RuntimeWorkspace.encoding w)).result 0
        (loadedState w stream port highRemaining lowWidth bounded fits table state) = state := by
  rw [loadedState_eq, resultSetConstant_eq]
  exact congrArg (fun label : Window.Raw (w + 1) => (state.1, label))
    (resultSetConstant_zero_xor (Window.encoding_surjective (w + 1))
      (Window.resultWord (Nat.le_succ w) port)
      (Window.resultWord_distinct (Nat.le_succ w) port)
      (Window.Query.selectedWord stream highRemaining lowWidth bounded table state.2) state.2 zero)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
