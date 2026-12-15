/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Workspace
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Compose
import all QuantumAlg.Components.Encoded.BitGates.QubitPrimitive

/-!
# The same runtime arithmetic bank beside the complete existing window frame

The outer ambient bank is Window.Raw (w+1) times the independent runtime
workspace. Actual zero preparation uses the equivalent workspace-first
physical order. Both changes are static full placements with real wire maps.
The two forward native calls below share the exact same physical workspace.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec BinaryLabelEncoding

abbrev Ambient (w : Nat) := Window.Raw (w + 1) × RuntimeWorkspace.Data w

def ambientEncoding (w : Nat) : BinaryLabelEncoding (Ambient w) :=
  Window.Workspace.encoding (RuntimeWorkspace.encoding w) (w + 1)

abbrev Prefix (w : Nat) := RuntimeWorkspace.Data w × Window.Raw (w + 1)

def prefixEncoding (w : Nat) : BinaryLabelEncoding (Prefix w) :=
  .prod (RuntimeWorkspace.encoding w) (Window.encoding (w + 1))

/-- The semantic ambient order and physical preparation order use one certified wire swap. -/
def prefixView (w : Nat) : FullPlacement (ambientEncoding w) (prefixEncoding w) :=
  FullPlacement.prodSwap (Window.encoding (w + 1)) (RuntimeWorkspace.encoding w)

/-- Query and phase consumers must map every original Window address by this exact offset. -/
lemma prefixView_window_wire (w : Nat) (index : Fin (Window.encoding (w + 1)).width) :
    (prefixView w).mappedWire
      (Fin.castAdd (RuntimeWorkspace.encoding w).width index) =
        Fin.natAdd (RuntimeWorkspace.encoding w).width index :=
  FullPlacement.prodSwap_mappedWire_left _ _ index

/-- The separately prepared workspace is the actual physical prefix. -/
lemma prefixView_workspace_wire (w : Nat) (index : Fin (RuntimeWorkspace.encoding w).width) :
    (prefixView w).mappedWire
      (Fin.natAdd (Window.encoding (w + 1)).width index) =
        Fin.castAdd (Window.encoding (w + 1)).width index :=
  FullPlacement.prodSwap_mappedWire_right _ _ index

/-- This same concrete placement transports query/phase lenses; it emits no permutation gate. -/
def ambientBit (w : Nat) (bit : EncodedBit (ambientEncoding w)) :
    EncodedBit (prefixEncoding w) := (prefixView w).placeBit bit

lemma ambientBit_get (w : Nat) (bit : EncodedBit (ambientEncoding w)) (state : Prefix w) :
    (ambientBit w bit).get state = bit.get (state.2, state.1) := rfl

abbrev suffixEncoding (w : Nat) :=
  BinaryLabelEncoding.prod Window.addressEncoding (Window.extraEncoding (w + 1))

/-- Extend the original native point frame by the exact retained window suffix. -/
def nativeView (w : Nat) :
    FullPlacement (.prod (RuntimeWorkspace.prefixEncoding w (w + 1)) (suffixEncoding w))
      (prefixEncoding w) :=
  (((RuntimeWorkspace.prefixView w (w + 1)).inverse.appendRight (suffixEncoding w)).compose
    (Window.Workspace.placement (RuntimeWorkspace.encoding w) (w + 1))).compose (prefixView w)

lemma nativeView_grouping (w : Nat) (state : Prefix w) :
    (nativeView w).grouping state = ((state.1, state.2.1), state.2.2) := rfl

/-- Every original native gate is placed beside the same retained address and selector words. -/
def callGates (w : Nat) (ports : RuntimeCoordinates.Ports) : List (GateSpec (prefixEncoding w)) :=
  ((RuntimeNative.gates (Nat.le_succ w) ports).map (GateSpec.prodLeft (suffixEncoding w))).map
    (nativeView w).placeGate

/-- Both forward arithmetic calls use the same literal wire map and no allocation wrapper. -/
def twoGates (w : Nat) (ports : RuntimeCoordinates.Ports) : List (GateSpec (prefixEncoding w)) :=
  callGates w ports ++ callGates w ports

lemma callGates_step (w : Nat) (ports : RuntimeCoordinates.Ports) (state : Prefix w) :
    stepList (callGates w ports) state =
      let out := stepList (RuntimeNative.gates (Nat.le_succ w) ports) (state.1, state.2.1)
      (out.1, (out.2, state.2.2)) := by
  rw [callGates, FullPlacement.placeGates_step]
  unfold FullPlacement.step
  rw [GateSpec.stepList_prodLeft]
  rfl

/-- The complete original address and selector suffix is retained after both actual calls. -/
lemma twoGates_suffix (w : Nat) (ports : RuntimeCoordinates.Ports) (state : Prefix w) :
    (stepList (twoGates w ports) state).2.2 = state.2.2 := by
  rw [twoGates, GateSpec.stepList_append, callGates_step, callGates_step]

/-- The two calls retain all elementary events of both original native products. -/
lemma callGates_events (w : Nat) (ports : RuntimeCoordinates.Ports) :
    (callGates w ports).map (GateSpec.event .empty) =
      (QuantumAlg.MAU.Multiplication.RuntimeModulus.gates (w + 1) w).map
        (GateSpec.event .empty) := by
  unfold callGates
  rw [List.map_map]
  simp only [Function.comp_def, FullPlacement.placeGate_event]
  rw [GateSpec.map_event_prodLeft]
  exact RuntimeNative.gates_events (Nat.le_succ w) ports

lemma twoGates_events (w : Nat) (ports : RuntimeCoordinates.Ports) :
    (twoGates w ports).map (GateSpec.event .empty) =
      (QuantumAlg.MAU.Multiplication.RuntimeModulus.gates (w + 1) w).map
        (GateSpec.event .empty) ++
      (QuantumAlg.MAU.Multiplication.RuntimeModulus.gates (w + 1) w).map
        (GateSpec.event .empty) := by
  rw [twoGates, List.map_append, callGates_events]

/-- The entire actual two-call list remains phase-correct on every complete ambient label. -/
lemma twoGates_realizes (w : Nat) (ports : RuntimeCoordinates.Ports)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (prefixEncoding w)
      (programList (QubitLayout.canonical _) .empty (twoGates w ports)) environment
      (stepList (twoGates w ports)) :=
  realizesList (QubitLayout.canonical _) .empty (twoGates w ports) environment

/-- The unique loader targets precisely the real independent modulus prefix word. -/
def modulusBit (w : Nat) (index : Fin (w + 1)) : EncodedBit (prefixEncoding w) :=
  prodLeftBit (RuntimeWorkspace.encoding w) (Window.encoding (w + 1))
    (prodLeftBit (finIdentity (w + 1))
      (.prod RuntimeWorkspace.flagsEncoding
        (.prod (finIdentity w)
          (QuantumAlg.MAU.Multiplication.RuntimeModulus.Bank.historyEncoding (w + 1) w)))
      (finIdentityBit (w + 1) (WireAddress.littleEndianWire index)))

def modulusWord (w : Nat) : EncodedBit.Word (prefixEncoding w) (w + 1) := ⟨modulusBit w⟩

lemma modulusBit_get (w : Nat) (index : Fin (w + 1)) (state : Prefix w) :
    (modulusBit w index).get state = state.1.1.val.testBit index.val := by
  change state.1.1.val.testBit
    (WireAddress.bitIndex (WireAddress.littleEndianWire index)).val = _
  rw [WireAddress.bitIndex_littleEndianWire]

lemma modulusBit_wire (w : Nat) (index : Fin (w + 1)) :
    (modulusBit w index).wire.val = w - index.val := rfl

lemma modulusWord_distinct (w : Nat) :
    Function.Injective (fun index => ((modulusWord w).bit index).wire) := by
  intro first second same
  apply Fin.ext
  have values := congrArg Fin.val same
  change (modulusBit w first).wire.val = (modulusBit w second).wire.val at values
  rw [modulusBit_wire, modulusBit_wire] at values
  have firstBound := first.isLt
  have secondBound := second.isLt
  omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
