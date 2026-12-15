/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Record
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Store.Array

/-!
# Complete stored columns through the runtime query

The actual returned record retains every complete array. In particular a
later query reads the same original table column after measurement and
feedback. The record still contains every actual measurement and feedback
value; the equalities describe its protected array reads.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

variable (w : Nat) {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (stream : Fin 2) (highRemaining lowWidth : Nat)
  (addressBound : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ w)
  (same : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (arrays : ClassicalRoutines.EllipticCurve.WindowTables.Arrays ctx
    w (2 ^ (highRemaining + lowWidth + 1)))
  (output : Fin w → CWriteRef ctx (.finite 2)) (mask : CWriteRef ctx (.bits w))
  (parity : Fin (2 ^ lowWidth) → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
  (occurrence : Fin 6)

/-- Every real runtime-query outcome retains all entries of every complete array. -/
lemma record_read_array {length : Nat} {element : CShape}
    (observed : CStorageRef ctx (.fixedVector length element)) (store : Store ctx)
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := .empty)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width) same
        ((queryPlacement w stream .work1 highRemaining lowWidth addressBound fits same
          output mask parity temporary).frame.result) output)).Path) :
    (record w (services := services) stream highRemaining lowWidth addressBound fits same arrays
      output mask parity temporary occurrence store path).1.read (.storage observed) =
      store.read (.storage observed) :=
  (storedParameters w stream highRemaining lowWidth addressBound fits same arrays
    output mask parity temporary occurrence).insertedRecord_read_array
      (services := services)
      (nativeBody w stream highRemaining lowWidth addressBound fits same occurrence)
      observed store path

/-- Any later column is read from the same complete array after the actual returned record. -/
lemma record_tableColumn (column : Fin 5) (store : Store ctx)
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := .empty)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width) same
        ((queryPlacement w stream .work1 highRemaining lowWidth addressBound fits same
          output mask parity temporary).frame.result) output)).Path) :
    RuntimeTable.tableValue
      ((record w (services := services) stream highRemaining lowWidth addressBound fits same arrays
        output mask parity temporary occurrence store path).1.read
          (.storage (arrays.column column).toCStorageRef)) =
      RuntimeTable.tableValue (store.read (.storage (arrays.column column).toCStorageRef)) := by
  exact congrArg RuntimeTable.tableValue
    (record_read_array w stream highRemaining lowWidth addressBound fits same arrays
      output mask parity temporary occurrence (arrays.column column).toCStorageRef store path)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
