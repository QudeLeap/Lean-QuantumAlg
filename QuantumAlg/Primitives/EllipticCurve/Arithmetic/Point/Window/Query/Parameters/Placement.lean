/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Unlookup
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.QueryShape
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Query.Placement
import all Mathlib.Data.Nat.Log

/-!
# Field-width runtime queries on the complete physical window bank

Every result and selector position belongs to the supplied real capacity.
The actual balanced mask tree has height `clog 2 fieldWidth`. The query
reads the original runtime source reference, physically measures the entire
field result and retains the paid same-table parity feedback. The source
digit determines its split through the certified physical result width.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution

variable {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)

/-- Literal existing wires and classical cells determine the complete actual query. -/
def queryPlacement {ctx : RuntimeCtx .quantum} (stream : Fin 2) (port : WordPort)
    (highRemaining lowWidth : Nat) (addressBound : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ fieldWidth)
    (sameWires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (output : Fin fieldWidth → CWriteRef ctx (.finite 2))
    (mask : CWriteRef ctx (.bits fieldWidth))
    (parity : Fin (2 ^ lowWidth) → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit) :
    ClassicalRoutines.EllipticCurve.WindowTables.Outer.QueryPlacement
      (encoding capacity) ctx fieldWidth lowWidth highRemaining where
  frame := unlookup within stream port highRemaining lowWidth addressBound fits
  lookup := selector capacity stream (highRemaining + lowWidth) addressBound
  outsideAddress := fun bit _ => resultWord_address within port bit _
  outsideStack := fun bit label =>
    resultWord_stack within port bit stream (highRemaining + lowWidth) addressBound label
  physical := QubitLayout.canonical (encoding capacity).width
  sameWires := sameWires
  output := output
  mask := mask
  parity := parity
  temporary := temporary
  height := Nat.clog 2 fieldWidth
  covered := Nat.le_pow_clog (by decide) fieldWidth

/-- The chronological source digit supplies the actual result-bounded split. -/
def indexedQueryPlacement {ctx : RuntimeCtx .quantum} {totalBits : Nat}
    (index : Sampling.WindowIndex totalBits) (positive : 0 < fieldWidth)
    (stream : Fin 2) (port : WordPort)
    (sameWires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (output : Fin fieldWidth → CWriteRef ctx (.finite 2))
    (mask : CWriteRef ctx (.bits fieldWidth))
    (parity : Fin (2 ^ index.queryLowWidth fieldWidth) → CWriteRef ctx .bit)
    (temporary : CWriteRef ctx .bit) :
    ClassicalRoutines.EllipticCurve.WindowTables.Outer.QueryPlacement
      (encoding capacity) ctx fieldWidth (index.queryLowWidth fieldWidth)
      (index.queryHighRemaining fieldWidth) :=
  queryPlacement within stream port (index.queryHighRemaining fieldWidth)
    (index.queryLowWidth fieldWidth) (index.queryAddressBound fieldWidth)
    (index.queryUnary_fits fieldWidth positive) sameWires output mask parity temporary

/-- Splitting never changes the original full digit or the actual source array's length. -/
lemma indexedQuery_table_length {totalBits : Nat} (index : Sampling.WindowIndex totalBits) :
    2 ^ (index.queryHighRemaining fieldWidth + index.queryLowWidth fieldWidth + 1) =
      2 ^ index.activeWidth := by
  rw [index.queryAddressWidth]
  congr 1
  have positive := index.activeWidth_positive
  unfold Sampling.WindowIndex.lowerWidth
  omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
