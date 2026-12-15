/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Pattern
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Stream

/-!
# Original stream coordinates for the runtime ordinary query sum

The same static stream placement exchanges the original C and W roles and
retains N and every address coordinate. The independent runtime workspace
is prepended unchanged. The existing query occurrence selects its original
port assignment; no lookup, clearing, occurrence loop or Window driver is
reimplemented here.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open EncodedBit

/-- The original stream layout beside the actual independently prepared runtime workspace. -/
def streamPlacement (w : Nat) (stream : Fin 2) :
    FullPlacement (RuntimeBank.prefixEncoding w) (RuntimeBank.prefixEncoding w) :=
  Window.prependPlacement (RuntimeWorkspace.encoding w) (Window.streamPlacement (w + 1) stream)

/-- The full grouping retains the complete workspace and uses the original stream grouping. -/
lemma streamPlacement_grouping (w : Nat) (stream : Fin 2) (state : RuntimeBank.Prefix w) :
    (streamPlacement w stream).grouping state =
      (state.1, (Window.streamPlacement (w + 1) stream).grouping state.2) := rfl

/-- Each old Window wire uses its actual stream map after the same workspace prefix. -/
lemma streamPlacement_window_wire (w : Nat) (stream : Fin 2)
    (index : Fin (Window.encoding (w + 1)).width) :
    (streamPlacement w stream).mappedWire
        (Fin.natAdd (RuntimeWorkspace.encoding w).width index) =
      Fin.natAdd (RuntimeWorkspace.encoding w).width
        ((Window.streamPlacement (w + 1) stream).mappedWire index) :=
  Window.prependPlacement_right (RuntimeWorkspace.encoding w) _ index

/-- The existing query port assignment selects the actual ordinary padded arithmetic program. -/
def ordinaryProgram (w : Nat) (stream : Fin 2) (occurrence : Fin 6) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum :=
  (streamPlacement w stream).place
    (RuntimeAddition.windowProgram w (Window.QueryColumns.assignment occurrence))

/-- Complete label action in the same real stream coordinates, including every retained suffix. -/
def ordinaryStep (w : Nat) (stream : Fin 2) (occurrence : Fin 6) :
    RuntimeBank.Prefix w → RuntimeBank.Prefix w :=
  (streamPlacement w stream).step
    (RuntimeAddition.windowStep w (Window.QueryColumns.assignment occurrence))

/-- The physically placed ordinary sum realizes this full-label action with exact basis phases. -/
lemma ordinaryProgram_realizes (w : Nat) (stream : Fin 2) (occurrence : Fin 6)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (RuntimeBank.prefixEncoding w)
      (ordinaryProgram w stream occurrence) environment (ordinaryStep w stream occurrence) :=
  (streamPlacement w stream).place_realizes
    (RuntimeAddition.windowProgram_realizes w (Window.QueryColumns.assignment occurrence)
      environment)

/-- Static stream placement retains every charged native arithmetic event. -/
lemma ordinaryProgram_eventTrace (w : Nat) (stream : Fin 2) (occurrence : Fin 6) :
    (ordinaryProgram w stream occurrence).eventTrace =
      (MAU.ModularAddition.RuntimeModulus.Controlled.program (w + 1)).eventTrace :=
  ((streamPlacement w stream).place_eventTrace _).trans
    (RuntimeAddition.windowProgram_eventTrace w (Window.QueryColumns.assignment occurrence))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
