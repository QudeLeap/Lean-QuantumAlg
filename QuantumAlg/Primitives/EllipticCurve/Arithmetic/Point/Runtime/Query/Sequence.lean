/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import QuantumAlg.Components.Kets
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Record
import all QuantumAlg.Core.Execution.Instrument.Execution

/-!
# Complete execution of the first two runtime queries

The two actual query circuits execute in order. The second query reads the
Store returned by the first, while both chronological paths remain with the
original hidden state and History. The block equation holds for arbitrary
mixed, subnormalized input states and arbitrary Reference. No arithmetic or
clean-state condition is needed for this execution equation.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup
open scoped BigOperators

local instance {A : Type} : DecidableEq A := Classical.decEq A

/-- The exact common amplitude of two complete query measurement words. -/
def runtimeFirstTwoAmplitude (width : Nat) : ℂ :=
  ((NormalizedVector.invSqrt2 : ℂ) ^ width) * ((NormalizedVector.invSqrt2 : ℂ) ^ width)

variable (w : Nat) {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (stream : Fin 2) (highRemaining lowWidth : Nat)
  (bounded : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ w)
  (same : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (arrays : ClassicalRoutines.EllipticCurve.WindowTables.Arrays ctx
    w (2 ^ (highRemaining + lowWidth + 1)))
  (output : Fin w → CWriteRef ctx (.finite 2)) (mask : CWriteRef ctx (.bits w))
  (parity : Fin (2 ^ lowWidth) → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)

private abbrev queryAt (occurrence : Fin 6) :=
  circuit w (services := services) stream highRemaining lowWidth bounded fits same
    arrays output mask parity temporary occurrence

private abbrev recordAt (occurrence : Fin 6) :=
  record w (services := services) stream highRemaining lowWidth bounded fits same
    arrays output mask parity temporary occurrence

/-- The first two original query circuits, composed in their actual execution order. -/
def runtimeFirstTwo :=
  (queryAt w (services := services) stream highRemaining lowWidth bounded fits same
    arrays output mask parity temporary 0).seq
      (queryAt w stream highRemaining lowWidth bounded fits same arrays output mask parity
        temporary 1)

/-- Both complete query paths retain the actual intermediate and final Stores. -/
def runtimeFirstTwoRecord (store : Store ctx)
    (outcomes : runtimeQueryOutcome w (services := services) stream highRemaining lowWidth
      bounded fits same output mask parity temporary ×
        runtimeQueryOutcome w (services := services) stream highRemaining lowWidth bounded fits
          same output mask parity temporary) :
    Store ctx × (runtimeFirstTwo w (services := services) stream highRemaining lowWidth bounded fits
      same arrays output mask parity temporary).Path :=
  Instrument.sequenceRetainedRecord
    (queryAt w stream highRemaining lowWidth bounded fits same
      arrays output mask parity temporary 0)
    (queryAt w stream highRemaining lowWidth bounded fits same
      arrays output mask parity temporary 1)
    (recordAt w stream highRemaining lowWidth bounded fits same
      arrays output mask parity temporary 0)
    (recordAt w stream highRemaining lowWidth bounded fits same
      arrays output mask parity temporary 1)
    store outcomes.1 outcomes.2

/-- The second branch reads the Store actually returned by the first query. -/
def runtimeFirstTwoOperator (store : Store ctx)
    (outcomes : runtimeQueryOutcome w (services := services) stream highRemaining lowWidth
      bounded fits same output mask parity temporary ×
        runtimeQueryOutcome w (services := services) stream highRemaining lowWidth bounded fits
          same output mask parity temporary)
    (environment : OracleModel.empty.Interpretation) (Reference : Register) :
    HilbertOperator (ctx.register.prod Reference) :=
  branchAt w stream highRemaining lowWidth bounded fits same arrays output mask parity temporary 1
      (recordAt w stream highRemaining lowWidth bounded fits same
        arrays output mask parity temporary 0 store outcomes.1).1 outcomes.2 environment Reference *
    branchAt w stream highRemaining lowWidth bounded fits same arrays output mask parity temporary 0
      store outcomes.1 environment Reference

/-- The real sequential interpreter retains all Store fibers, hidden states, histories and paths.
This exact block equation does not assume normalized states or an arithmetic input domain. -/
lemma runtimeFirstTwo_block_matrix
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (runtimeFirstTwo w (services := services) stream highRemaining lowWidth
        bounded fits same arrays output mask parity temporary).Path))) :
    (((runtimeFirstTwo w stream highRemaining lowWidth bounded fits same arrays output mask
      parity temporary).execute environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History), ∑ firstPath, ∑ secondPath,
        if Instrument.retainedRecord
            (runtimeFirstTwoRecord w stream highRemaining lowWidth bounded fits same arrays output
              mask parity temporary) original (firstPath, secondPath) = result then
          runtimeFirstTwoOperator w stream highRemaining lowWidth bounded fits same arrays output
              mask parity temporary original.1 (firstPath, secondPath)
              environment.quantum Reference *
            (state.block original).matrix *
              (runtimeFirstTwoOperator w stream highRemaining lowWidth bounded fits same arrays
                output mask parity temporary original.1 (firstPath, secondPath) environment.quantum
                Reference).conjTranspose
        else 0 := by
  exact Instrument.execute_sequenceRetainedBlocks
    (queryAt w stream highRemaining lowWidth bounded fits same
      arrays output mask parity temporary 0)
    (queryAt w stream highRemaining lowWidth bounded fits same
      arrays output mask parity temporary 1)
    (recordAt w stream highRemaining lowWidth bounded fits same
      arrays output mask parity temporary 0)
    (recordAt w stream highRemaining lowWidth bounded fits same
      arrays output mask parity temporary 1)
    (fun reference store path => branchAt w stream highRemaining lowWidth bounded fits same arrays
      output mask parity temporary 0 store path environment.quantum reference)
    (fun reference store path => branchAt w stream highRemaining lowWidth bounded fits same arrays
      output mask parity temporary 1 store path environment.quantum reference)
    environment
    (fun reference _ _ current selected => circuit_block_matrix w stream highRemaining lowWidth
      bounded fits same arrays output mask parity temporary 0
      environment reference current selected)
    (fun reference _ _ current selected => circuit_block_matrix w stream highRemaining lowWidth
      bounded fits same arrays output mask parity temporary 1
      environment reference current selected)
    Reference state result

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
