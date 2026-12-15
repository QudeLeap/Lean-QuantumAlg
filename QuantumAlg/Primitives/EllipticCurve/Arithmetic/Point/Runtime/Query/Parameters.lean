/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Frame.Prefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Layout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Parameters

/-!
# The original field-width query on the complete runtime arithmetic bank

The old Window result, address, unary and high-prefix systems are shifted
past the separately prepared runtime workspace. The actual source and all
classical result cells are supplied unchanged to the existing insertion
circuit. Query masks have field width w; point arithmetic and its independent
reset retain capacity w+1. No second lookup or unlookup program is defined.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

variable (w : Nat)

/-- Existing runtime storage and shifted original wires determine the same field-width query. -/
def queryPlacement {ctx : RuntimeCtx .quantum} (stream : Fin 2) (port : WordPort)
    (highRemaining lowWidth : Nat) (addressBound : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ w)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (output : Fin w → CWriteRef ctx (.finite 2)) (mask : CWriteRef ctx (.bits w))
    (parity : Fin (2 ^ lowWidth) → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit) :
    ClassicalRoutines.EllipticCurve.WindowTables.Outer.QueryPlacement
      (RuntimeBank.prefixEncoding w) ctx w lowWidth highRemaining where
  frame := (Window.unlookup (Nat.le_succ w) stream port highRemaining lowWidth
    addressBound fits).prepend (RuntimeWorkspace.encoding w)
  lookup := (Window.selector (w + 1) stream (highRemaining + lowWidth)
    addressBound).prepend (RuntimeWorkspace.encoding w)
  outsideAddress := by
    intro bit label same
    exact Window.resultWord_address (Nat.le_succ w) port bit
      ⟨label.val, lt_of_lt_of_le label.isLt addressBound⟩
      (right_wire_injective (RuntimeWorkspace.encoding w) same)
  outsideStack := by
    intro bit label same
    exact Window.resultWord_stack (Nat.le_succ w) port bit stream
      (highRemaining + lowWidth) addressBound label
      (right_wire_injective (RuntimeWorkspace.encoding w) same)
  physical := QubitLayout.canonical (RuntimeBank.prefixEncoding w).width
  sameWires := sameWires
  output := output
  mask := mask
  parity := parity
  temporary := temporary
  height := Nat.clog 2 w
  covered := Nat.le_pow_clog (by decide) w

/-- The chronological original digit determines the same bounded unlookup split. -/
def indexedQueryPlacement {ctx : RuntimeCtx .quantum} {totalBits : Nat}
    (index : Window.Sampling.WindowIndex totalBits) (positive : 0 < w)
    (stream : Fin 2) (port : WordPort)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (output : Fin w → CWriteRef ctx (.finite 2)) (mask : CWriteRef ctx (.bits w))
    (parity : Fin (2 ^ index.queryLowWidth w) → CWriteRef ctx .bit)
    (temporary : CWriteRef ctx .bit) :
    ClassicalRoutines.EllipticCurve.WindowTables.Outer.QueryPlacement
      (RuntimeBank.prefixEncoding w) ctx w (index.queryLowWidth w)
      (index.queryHighRemaining w) :=
  queryPlacement w stream port (index.queryHighRemaining w) (index.queryLowWidth w)
    (index.queryAddressBound w) (index.queryUnary_fits w positive) sameWires
    output mask parity temporary

/-- The actual inserted cycle reads precisely the original source reference. -/
lemma queryPlacement_source {ctx : RuntimeCtx .quantum} (stream : Fin 2) (port : WordPort)
    (highRemaining lowWidth : Nat) (addressBound : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ w)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (output : Fin w → CWriteRef ctx (.finite 2)) (mask : CWriteRef ctx (.bits w))
    (parity : Fin (2 ^ lowWidth) → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (source : CInputRef ctx
      (.fixedVector (2 ^ (highRemaining + lowWidth + 1)) (.unsignedWord w))) :
    ((queryPlacement w stream port highRemaining lowWidth addressBound fits sameWires
      output mask parity temporary).parameters source).source = source := rfl

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
