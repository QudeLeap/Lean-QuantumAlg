/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Time
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Reset.State
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Reusable.Reference
import all QuantumAlg.Core.Execution.Reference.Observation
import all QuantumAlg.Core.Execution.Measurement.Fibers
import all QuantumAlg.Core.Execution.Basis.Seeded.Observation

/-! # The real paid round exposes its Born weights with the original reference -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data
local instance (p : Prop) : Decidable p := Classical.propDecidable p

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}

private lemma reset_retained_reference
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (scratch : CWriteRef ctx (.finite 2)) (environment : (geometry.model G).Environment)
    {shape : CShape} (observed : CInputRef ctx shape) (aside : scratch.key ∉ observed.storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((geometry.model G).HiddenState × History))
    (weight : shape.Value → ℂ) (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((clearCode qubits scratch).execute environment Reference state)
      (fun row _ => weight (row.1.read observed)) leftRef rightRef =
    ExecutionState.referenceFiberSum state (fun row _ => weight (row.1.read observed))
      leftRef rightRef := by
  let cleared := (clearCode qubits scratch).execute environment Reference state
  let value := fun store : Store ctx => store.read observed
  rw [← ExecutionState.referenceFiberSum_observation_fibers cleared
    (fun row _ => value row.1) weight, ← ExecutionState.referenceFiberSum_observation_fibers
    state (fun row _ => value row.1) weight]
  apply Finset.sum_congr rfl
  intro sample _
  apply congrArg (fun coefficient : ℂ => weight sample * coefficient)
  rw [Reusable.indicator_reference, Reusable.indicator_reference]
  have item (basis : ctx.register.Index) :=
    roundReset_retained_entry geometry qubits scratch (G := G) environment observed
      sample aside state basis basis leftRef rightRef
  have zeroOnly (coefficient : ℂ) :
      (∑ basis : ctx.register.Index,
        if basis = ctx.quantumLayout.zeroLabel ∧ basis = ctx.quantumLayout.zeroLabel then
          coefficient else 0) = coefficient := by
    simp only [and_self, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact (Finset.sum_congr rfl (fun basis _ => item basis)).trans (zeroOnly _)

variable (prepare : Circuit (geometry.model G) ctx ctx)
    (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (readouts : List (ZReadout ctx)) (scratch : CWriteRef ctx (.finite 2))
    (environment : (geometry.model G).Environment)

private def actualMeasuredStore (store : Store ctx) (basis : ctx.register.Index) : Store ctx :=
  let path := Circuit.measurementBasisPath (allowAllocation := true)
    (gates := AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1))
    (oracles := geometry.oracleModel) (operations := BitWord.model)
    (classicalOracles := ClassicalFiniteGroupOracle.model G) readouts basis
  Circuit.writeMeasurementPath (allowAllocation := true) readouts store path

/-- Retained observations of the full executed round are exactly the measured native basis
weights. The physical reset is included and preserves the whole reference coefficient. -/
lemma round_actual_read_reference {shape : CShape}
    (observed : CInputRef ctx shape) (aside : scratch.key ∉ observed.storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((geometry.model G).HiddenState × History))
    (weight : shape.Value → ℂ) (leftRef rightRef : Reference.Index) :
    let header := prepare.seq (queryCode (G := G) same)
    let native := (fourierCode (G := G) same).execute environment Reference
      (header.execute environment Reference state)
    ExecutionState.referenceFiberSum
      ((roundWithPreparation prepare same qubits readouts scratch).execute
        environment Reference state)
      (fun row _ => weight (row.1.read observed)) leftRef rightRef =
    ExecutionState.referenceFiberSum native
      (fun row basis => weight ((actualMeasuredStore (geometry := geometry) (G := G)
        readouts row.1 basis).read observed)) leftRef rightRef := by
  let header := prepare.seq (queryCode (G := G) same)
  let transform := fourierCode (G := G) same
  let measure := observeCode (geometry := geometry) (G := G) readouts
  let clear := clearCode (geometry := geometry) (G := G) qubits scratch
  let prepared := header.execute environment Reference state
  let native := transform.execute environment Reference prepared
  let measured := measure.execute environment Reference native
  let ledger (store : Store ctx) := weight (store.read observed)
  have unpack := Circuit.referenceFiberSum_execute_seq header
    (transform.seq (measure.seq clear)) environment state ledger leftRef rightRef
  have fourier := Circuit.referenceFiberSum_execute_seq transform
    (measure.seq clear) environment prepared ledger leftRef rightRef
  have finish := Circuit.referenceFiberSum_execute_seq measure clear environment
    native ledger leftRef rightRef
  have reset := reset_retained_reference qubits scratch environment observed aside
    measured weight leftRef rightRef
  have measuredFrame := Circuit.measurementSequence_referenceFiberSum
    (allowAllocation := true) readouts environment native
    (fun row _ => weight (row.1.read observed)) leftRef rightRef
  exact unpack.trans (fourier.trans (finish.trans (reset.trans measuredFrame)))

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
