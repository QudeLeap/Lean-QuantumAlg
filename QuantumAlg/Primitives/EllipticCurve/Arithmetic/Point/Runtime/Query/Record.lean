/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Construction
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Store

/-!
# Complete records and original input reads of the concrete runtime query

The runtime arithmetic word is inserted between the original paid column
load and its measured same-column unlookup. The full returned record retains
every outcome and the actual chronological Path. Protected structural reads
are preserved without imposing an arithmetic domain or a clean quantum input.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup
open scoped BigOperators

local instance {A : Type} : DecidableEq A := Classical.decEq A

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

/-- All real measurement paths of the fixed query result word. -/
private abbrev runtimeQueryOutcome :=
  (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := .empty)
    (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
    (resultReadouts (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width) same
      ((queryPlacement w stream .work1 highRemaining lowWidth addressBound fits same
        output mask parity temporary).frame.result) output)).Path

/-- The complete encoded label on the actual ordered physical wires. -/
def basisLabel (label : RuntimeBank.Prefix w) : ctx.register.Index :=
  measuredEncodedBasis (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width) same label

private def storedParameters :=
  Window.QueryConstruction.parameters
    (queryPlacement w stream .work1 highRemaining lowWidth addressBound fits same
      output mask parity temporary) arrays occurrence

private def nativeBody := unitaryOfEqualWires _ _ same
  (body w (positive_of_fits fits) stream (highRemaining + lowWidth) addressBound occurrence)

/-- The actual physical branch at the original Store and measurement path. -/
private def branchAt (occurrence : Fin 6) (store : Store ctx)
    (path : runtimeQueryOutcome w (services := services) stream highRemaining lowWidth
      addressBound fits same output mask parity temporary)
    (environment : OracleModel.empty.Interpretation) (Reference : Register) :
    HilbertOperator (ctx.register.prod Reference) :=
  (storedParameters w stream highRemaining lowWidth addressBound fits same arrays
    output mask parity temporary occurrence).insertedBranchOperator
      (nativeBody w stream highRemaining lowWidth addressBound fits same occurrence)
      store path environment Reference

/-- The concrete runtime query is the original complete inserted-cycle constructor. -/
lemma circuit_eq_inserted :
    circuit w (services := services) stream highRemaining lowWidth addressBound fits same
        arrays output mask parity temporary occurrence =
      (storedParameters w stream highRemaining lowWidth addressBound fits same arrays
        output mask parity temporary occurrence).insertedCircuit
          (nativeBody w stream highRemaining lowWidth addressBound fits same occurrence) := rfl

/-- The true measurement outcomes index the original load, arithmetic and feedback record. -/
def record (store : Store ctx)
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := .empty)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width) same
        ((queryPlacement w stream .work1 highRemaining lowWidth addressBound fits same
          output mask parity temporary).frame.result) output)).Path) :
    Store ctx × (circuit w (services := services) stream highRemaining lowWidth addressBound fits
      same arrays output mask parity temporary occurrence).Path :=
  (storedParameters w stream highRemaining lowWidth addressBound fits same arrays
    output mask parity temporary occurrence).insertedRecord (services := services)
      (nativeBody w stream highRemaining lowWidth addressBound fits same occurrence) store path

/-- The classical Store component of the same complete query record. -/
def recordStore (store : Store ctx)
    (path : runtimeQueryOutcome w (services := services) stream highRemaining lowWidth
      addressBound fits same output mask parity temporary) : Store ctx :=
  (record w (ctx := ctx) (services := services)
    stream highRemaining lowWidth addressBound fits same arrays
    output mask parity temporary occurrence store path).1

/-- Every actual outcome preserves the entire protected structural input value. -/
lemma record_read_input {shape : CShape} (observed : CInputRef ctx shape)
    (outputFree : ∀ index, (output index).key ∉ observed.storageKeys)
    (maskFree : mask.key ∉ observed.storageKeys)
    (parityFree : ∀ index, (parity index).key ∉ observed.storageKeys)
    (temporaryFree : temporary.key ∉ observed.storageKeys) (store : Store ctx)
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := .empty)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width) same
        ((queryPlacement w stream .work1 highRemaining lowWidth addressBound fits same
          output mask parity temporary).frame.result) output)).Path) :
    (record w stream highRemaining lowWidth addressBound fits same arrays output mask parity
      temporary occurrence store path).1.read observed = store.read observed :=
  (storedParameters w stream highRemaining lowWidth addressBound fits same arrays
    output mask parity temporary occurrence).insertedRecord_read_input
      (nativeBody w stream highRemaining lowWidth addressBound fits same occurrence)
      observed outputFree maskFree parityFree temporaryFree store path

/-- Every full output block has the exact measured-record matrix, with arbitrary Reference. -/
lemma circuit_block_matrix
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (circuit w (services := services) stream highRemaining lowWidth addressBound fits
        same arrays output mask parity temporary occurrence).Path))) :
    (((circuit w stream highRemaining lowWidth addressBound fits same arrays output mask parity
      temporary occurrence).execute environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History), ∑ path,
        if Instrument.retainedRecord
          (record w (services := services) stream highRemaining lowWidth addressBound fits same
            arrays output mask parity temporary occurrence) original path = result then
          (storedParameters w stream highRemaining lowWidth addressBound fits same arrays
            output mask parity temporary occurrence).insertedBranchOperator
              (nativeBody w stream highRemaining lowWidth addressBound fits same occurrence)
              original.1 path environment.quantum Reference * (state.block original).matrix *
            ((storedParameters w stream highRemaining lowWidth addressBound fits same arrays
              output mask parity temporary occurrence).insertedBranchOperator
                (nativeBody w stream highRemaining lowWidth addressBound fits same occurrence)
                original.1 path environment.quantum Reference).conjTranspose
        else 0 :=
  (storedParameters w stream highRemaining lowWidth addressBound fits same arrays
    output mask parity temporary occurrence).insertedCircuit_block_matrix
      (nativeBody w stream highRemaining lowWidth addressBound fits same occurrence)
      environment Reference state result

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
