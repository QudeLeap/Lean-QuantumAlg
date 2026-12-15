/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Parameters
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unlookup.Retain
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Exchange

/-!
# One complete query bank beside the actual arithmetic workspace

The query uses the same result, address and selector positions for either
arithmetic backend. A full placement moves only the interpretation of the
core-plus-workspace body into that bank. All address and selector-deficit
systems are retained. The enclosing execution must pay for the workspace.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution

namespace Workspace

variable {Extra : Type} (extra : BinaryLabelEncoding Extra) (capacity : Nat)

/-- The complete original window bank followed by the supplied arithmetic workspace. -/
abbrev Raw := Window.Raw capacity × Extra

def encoding : BinaryLabelEncoding (Raw (Extra := Extra) capacity) :=
  .prod (Window.encoding capacity) extra

lemma encoding_width :
    (encoding extra capacity).width = (Window.encoding capacity).width + extra.width := rfl

/-- Place the complete core-plus-workspace bank beside the retained real window suffix. -/
def placement :
    EncodedBit.FullPlacement
      (.prod (.prod (Frame.encoding capacity) extra)
        (.prod addressEncoding (extraEncoding capacity))) (encoding extra capacity) :=
  EncodedBit.FullPlacement.exchangeRight (Frame.encoding capacity) extra
    (.prod addressEncoding (extraEncoding capacity))

/-- The actual arithmetic action preserves all fifteen address and paid deficit systems. -/
lemma placement_step (action : Frame.Raw capacity × Extra → Frame.Raw capacity × Extra)
    (state : Raw (Extra := Extra) capacity) :
    (placement extra capacity).step (fun pair => (action pair.1, pair.2)) state =
      (((action (state.1.1, state.2)).1, state.1.2), (action (state.1.1, state.2)).2) :=
  EncodedBit.FullPlacement.exchangeRight_step _ _ _ action state

/-- Every original point wire retains its actual absolute position in the full window bank. -/
lemma placement_point_wire (index : Fin (Frame.encoding capacity).width) :
    ((placement extra capacity).mappedWire
      (Fin.castAdd (15 + extraWidth capacity) (Fin.castAdd extra.width index))).val =
        index.val := by
  exact congrArg Fin.val (EncodedBit.FullPlacement.exchangeRight_first
    (Frame.encoding capacity) extra (.prod addressEncoding (extraEncoding capacity)) index)

/-- Every real workspace bit lies after the complete original window bank. -/
lemma placement_workspace_wire (index : Fin extra.width) :
    ((placement extra capacity).mappedWire
      (Fin.castAdd (15 + extraWidth capacity)
        (Fin.natAdd (Frame.encoding capacity).width index))).val =
      (Window.encoding capacity).width + index.val := by
  exact congrArg Fin.val (EncodedBit.FullPlacement.exchangeRight_middle
    (Frame.encoding capacity) extra (.prod addressEncoding (extraEncoding capacity)) index)

variable {capacity} {fieldWidth : Nat} (within : fieldWidth ≤ capacity)

/-- The same real query wires and stored outcomes beside a separately supplied workspace. -/
def queryPlacement {ctx : RuntimeCtx .quantum} (stream : Fin 2) (port : WordPort)
    (highRemaining lowWidth : Nat) (addressBound : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ fieldWidth)
    (sameWires : (QubitLayout.canonical (encoding extra capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (output : Fin fieldWidth → CWriteRef ctx (.finite 2))
    (mask : CWriteRef ctx (.bits fieldWidth))
    (parity : Fin (2 ^ lowWidth) → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit) :
    ClassicalRoutines.EllipticCurve.WindowTables.Outer.QueryPlacement
      (encoding extra capacity) ctx fieldWidth lowWidth highRemaining where
  frame := (unlookup within stream port highRemaining lowWidth addressBound fits).retainRight extra
  lookup := (selector capacity stream (highRemaining + lowWidth) addressBound).retainRight extra
  outsideAddress := fun bit _ =>
    EncodedBit.GateSpec.prodLeftWire_ne extra (resultWord_address within port bit _)
  outsideStack := fun bit label => EncodedBit.GateSpec.prodLeftWire_ne extra
    (resultWord_stack within port bit stream (highRemaining + lowWidth) addressBound label)
  physical := QubitLayout.canonical (encoding extra capacity).width
  sameWires := sameWires
  output := output
  mask := mask
  parity := parity
  temporary := temporary
  height := Nat.clog 2 fieldWidth
  covered := Nat.le_pow_clog (by decide) fieldWidth

end Workspace

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
