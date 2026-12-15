/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Parameters
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Stream
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Exceptional.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Backend
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Construction
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Program

/-!
# Concrete runtime arithmetic in the shared query constructors

The full runtime bank retains an independent modulus, two independent pads,
native work systems and the original Window address and selector suffix.
The actual ordinary and E-and-not-N controlled sums use the same occurrence
and port selection as the sparse implementation. The original whole-digit
Enable and its literal inverse surround the exact stream placement.

The existing insertion circuit loads and unlooks up the same field-width
column. Arithmetic and point reset use capacity w+1. The construction has
no classical modulus value, initialized-state witness or correctness
certificate as an input, and it defines no point or Window iteration.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open Execution EncodedBit

/-- The original physical suffix and stream layout surround the complete runtime point bank. -/
def placePoint (w : Nat) (stream : Fin 2)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (RuntimeWorkspace.prefixEncoding w (w + 1)).width).toQuantum) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum :=
  (streamPlacement w stream).place
    ((RuntimeBank.nativeView w).place
      (UnitaryCircuit.onBinaryPrefix (RuntimeBank.suffixEncoding w).width body))

/-- The concrete runtime words and actual static placement instantiate the shared arithmetic. -/
def backend (w : Nat) (positive : 0 < w) :
    Window.QueryColumns.Backend (RuntimeWorkspace.prefixEncoding w (w + 1)).width
      (RuntimeBank.prefixEncoding w).width where
  ordinary := RuntimeAddition.program w
  exceptional := RuntimeAddition.Exceptional.program w positive
  place := placePoint w
  enable := fun stream width bounded =>
    UnitaryCircuit.onBinarySuffix (RuntimeWorkspace.encoding w).width
      (Window.Enable.program (w + 1) stream width bounded)
  inverseEnable := fun stream width bounded =>
    UnitaryCircuit.onBinarySuffix (RuntimeWorkspace.encoding w).width
      (Window.Enable.inverseProgram (w + 1) stream width bounded)

/-- The complete runtime arithmetic word uses the same selected-body constructor. -/
def body (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) :=
  (backend w positive).body stream width bounded occurrence

/-- The ordinary occurrence contains the exact already-placed ordinary runtime sum. -/
lemma ordinary_body (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6)
    (ordinary : occurrence.val ≠ 3) :
    body w positive stream width bounded occurrence =
      (UnitaryCircuit.onBinarySuffix (RuntimeWorkspace.encoding w).width
        (Window.Enable.program (w + 1) stream width bounded)).seq
        ((ordinaryProgram w stream occurrence).seq
          (UnitaryCircuit.onBinarySuffix (RuntimeWorkspace.encoding w).width
            (Window.Enable.inverseProgram (w + 1) stream width bounded))) := by
  unfold body Window.QueryColumns.Backend.body Window.QueryColumns.Backend.pointBody
  rw [ite_eq_right ordinary]
  rfl

/-- Static placement retains every charged elementary event of the selected arithmetic word. -/
lemma body_eventTrace (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) :
    (body w positive stream width bounded occurrence).eventTrace =
      (Window.Enable.program (w + 1) stream width bounded).eventTrace ++
        (((backend w positive).pointBody occurrence).eventTrace ++
          (Window.Enable.inverseProgram (w + 1) stream width bounded).eventTrace) := by
  rw [body, Window.QueryColumns.Backend.body_eventTrace]
  have before : ((backend w positive).enable stream width bounded).eventTrace =
      (Window.Enable.program (w + 1) stream width bounded).eventTrace :=
    UnitaryCircuit.unitaryCircuit_onBinarySuffix_eventTrace
      (suffixWidth := (Window.encoding (w + 1)).width) (RuntimeWorkspace.encoding w).width
      (Window.Enable.program (w + 1) stream width bounded)
  have after : ((backend w positive).inverseEnable stream width bounded).eventTrace =
      (Window.Enable.inverseProgram (w + 1) stream width bounded).eventTrace :=
    UnitaryCircuit.unitaryCircuit_onBinarySuffix_eventTrace
      (suffixWidth := (Window.encoding (w + 1)).width) (RuntimeWorkspace.encoding w).width
      (Window.Enable.inverseProgram (w + 1) stream width bounded)
  let point := (backend w positive).pointBody occurrence
  have placed : (placePoint w stream point).eventTrace = point.eventTrace :=
    ((streamPlacement w stream).place_eventTrace
      ((RuntimeBank.nativeView w).place
        (UnitaryCircuit.onBinaryPrefix (RuntimeBank.suffixEncoding w).width point))).trans
      (((RuntimeBank.nativeView w).place_eventTrace
        (UnitaryCircuit.onBinaryPrefix (RuntimeBank.suffixEncoding w).width point)).trans
        (UnitaryCircuit.unitaryCircuit_onBinaryPrefix_eventTrace
          (prefixWidth := (RuntimeWorkspace.prefixEncoding w (w + 1)).width)
          (RuntimeBank.suffixEncoding w).width point))
  exact congrArg₂ List.append before (congrArg₂ List.append placed after)

/-- The actual field-width result already supplies the positive width needed by its real latch. -/
private lemma positive_of_fits {w lowWidth : Nat} (fits : 2 ^ lowWidth ≤ w) : 0 < w := by
  have power : 0 < 2 ^ lowWidth := by positivity
  omega

/-- One real column query on the full runtime bank, using the shared load/body/unlookup AST. -/
def circuit (w : Nat) {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (stream : Fin 2) (highRemaining lowWidth : Nat)
    (addressBound : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ w)
    (same : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (arrays : ClassicalRoutines.EllipticCurve.WindowTables.Arrays ctx
      w (2 ^ (highRemaining + lowWidth + 1)))
    (output : Fin w → CWriteRef ctx (.finite 2)) (mask : CWriteRef ctx (.bits w))
    (parity : Fin (2 ^ lowWidth) → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (occurrence : Fin 6) :
    Circuit (.quantum AlgorithmGate.model .empty BitWord.model services) ctx ctx false :=
  Window.QueryConstruction.circuit
    (queryPlacement w stream .work1 highRemaining lowWidth addressBound fits same
      output mask parity temporary) arrays
    (body w (positive_of_fits fits) stream (highRemaining + lowWidth) addressBound occurrence)
    occurrence

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
