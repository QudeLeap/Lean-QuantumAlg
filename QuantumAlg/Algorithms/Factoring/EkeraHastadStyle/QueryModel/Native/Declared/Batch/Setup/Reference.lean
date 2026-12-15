/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Caller
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Batch.Slots.Reference
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Initial
import all QuantumAlg.Core.Execution.Measurement.Cells.Observation
import all QuantumAlg.Core.Execution.Preparation.Observation

/-! # Reference preservation through original fixed sample and bank allocation -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (input : Input N)

private lemma initialized_input_reference {shape : CShape}
    (observed : CInputRef (storageContext base N) shape)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (storageContext base N) Reference ((model N).HiddenState × History))
    (weight : shape.Value → ℂ) (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((Declared.allocate (storageContext base N) (storage_empty base noQuantum N) N).execute
        (sourceEnvironment input) Reference ((Declared.prepare (storageContext base N)
          (storage_empty base noQuantum N) N).execute (sourceEnvironment input) Reference state))
      (fun entry _ => weight (entry.1.read
        (Native.liftInput (storageContext base N) (storage_empty base noQuantum N) N observed)))
        leftRef rightRef =
    ExecutionState.referenceFiberSum state (fun entry _ => weight (entry.1.read observed))
      leftRef rightRef := by
  let storage := storageContext base N
  let empty := storage_empty base noQuantum N
  let prepared := (Declared.prepare storage empty N).execute (sourceEnvironment input)
    Reference state
  let prior := MeasurementCells.liftInput 2 (Native.bankInput storage empty N observed)
    (measurementBits N)
  let retention := Circuit.retain (model := model N) (Native.cellsContext storage empty N)
    (Native.cellsContext storage empty N).canonicalFreshKey (.bits (measurementBits N))
    (Native.cellsContext storage empty N).canonicalFreshKey_fresh
  have split := Circuit.referenceFiberSum_execute_seq (environment := (sourceEnvironment input))
    (MeasurementCells.allocate (model := model N)
      (Native.bankContext storage empty N) 2 (measurementBits N))
    retention prepared
    (fun store => weight (store.read (Native.liftInput storage empty N observed)))
    leftRef rightRef
  have retained := Circuit.referenceFiberSum_execute_retain_input (environment :=
    (sourceEnvironment input))
    (gates := AlgorithmGate.model)
    (oracles := ShortDLP.declaredModel N (Native.parameters N))
    (operations := BitWord.model) (classicalOracles := .empty) prior
    (Native.cellsContext storage empty N).canonicalFreshKey (.bits (measurementBits N))
    (Native.cellsContext storage empty N).canonicalFreshKey_fresh
    ((MeasurementCells.allocate (model := model N)
      (Native.bankContext storage empty N) 2 (measurementBits N)).execute (sourceEnvironment
        input) Reference prepared)
    weight leftRef rightRef
  have cellsPreserved := MeasurementCells.allocate_referenceFiberSum_input (environment :=
    (sourceEnvironment input))
    (gates := AlgorithmGate.model)
    (oracles := ShortDLP.declaredModel N (Native.parameters N))
    (operations := BitWord.model) (classicalOracles := .empty)
    (Native.bankInput storage empty N observed) 2 (measurementBits N)
    prepared weight leftRef rightRef
  have preparationPreserved := Circuit.referenceFiberSum_execute_prepareZero_input (environment
    := (sourceEnvironment input))
    (gates := AlgorithmGate.model)
    (oracles := ShortDLP.declaredModel N (Native.parameters N))
    (operations := BitWord.model) (classicalOracles := .empty) observed
    storage.canonicalFreshKey (Native.layout N) storage.canonicalFreshKey_fresh
    (Native.allocationDisjoint storage empty N) state weight leftRef rightRef
  exact split.trans (retained.trans (cellsPreserved.trans preparationPreserved))

private lemma lifted_product {left right : CShape}
    (first : CInputRef (storageContext base N) left)
    (second : CInputRef (storageContext base N) right) :
    Native.liftInput (storageContext base N) (storage_empty base noQuantum N) N
      (.product first second) =
      .product
        (Native.liftInput (storageContext base N) (storage_empty base noQuantum N) N first)
        (Native.liftInput (storageContext base N) (storage_empty base noQuantum N) N second) := by
  exact congrArg
    (fun read : CInputRef
        (Native.cellsContext (storageContext base N) (storage_empty base noQuantum N) N)
        (.product left right) =>
      read.underRetained
        (Native.cellsContext (storageContext base N)
          (storage_empty base noQuantum N) N).canonicalFreshKey
        (.bits (measurementBits N))
        (Native.cellsContext (storageContext base N)
          (storage_empty base noQuantum N) N).canonicalFreshKey_fresh)
    (MeasurementCells.liftInput_product 2
      (Native.bankInput (storageContext base N) (storage_empty base noQuantum N) N first)
      (Native.bankInput (storageContext base N) (storage_empty base noQuantum N) N second)
      (measurementBits N))

private lemma fixedInput_product {left right : CShape}
    (first : CInputRef (sourceContext base N) left)
    (second : CInputRef (sourceContext base N) right) :
    fixedInput base N (.product first second) =
      .product (fixedInput base N first) (fixedInput base N second) :=
  congrArg
    (fun read : CInputRef
        (Native.Batch.Slots.samples (sourceContext base N) (measurementBits N) 16)
        (.product left right) =>
      read.underRetained
        (Native.Batch.Slots.samples (sourceContext base N) (measurementBits N) 16).canonicalFreshKey
        (.option (.unsignedWord (modulusBits N)))
        (Native.Batch.Slots.samples (sourceContext base N)
          (measurementBits N) 16).canonicalFreshKey_fresh)
    (Native.Batch.Slots.slotsInput_product (measurementBits N) first second 16)

private lemma fixedInput_storage {shape : CShape}
    (ref : CWriteRef (sourceContext base N) shape) :
    fixedInput base N (.storage ref.toCStorageRef) =
      .storage (Native.Batch.Slots.liftWrite N ref).toCStorageRef :=
  congrArg
    (fun read : CInputRef
        (Native.Batch.Slots.samples (sourceContext base N) (measurementBits N) 16) shape =>
      read.underRetained
        (Native.Batch.Slots.samples (sourceContext base N) (measurementBits N) 16).canonicalFreshKey
        (.option (.unsignedWord (modulusBits N)))
        (Native.Batch.Slots.samples (sourceContext base N)
          (measurementBits N) 16).canonicalFreshKey_fresh)
    (Native.Batch.Slots.slotsInput_storage (measurementBits N) ref 16)

private lemma fixedInput_reference {shape : CShape}
    (observed : CInputRef (sourceContext base N) shape)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (sourceContext base N) Reference ((model N).HiddenState × History))
    (weight : shape.Value → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((Native.Batch.Slots.allocate (model := model N) (sourceContext base N) N).execute
        (sourceEnvironment input) Reference state)
      (fun entry _ => weight (entry.1.read (fixedInput base N observed))) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => weight (entry.1.read observed)) left right := by
  let ctx := sourceContext base N
  let previous := Native.Batch.Slots.allocateSamples
    (model := model N) ctx (measurementBits N) 16
  let middle := Native.Batch.Slots.samples ctx (measurementBits N) 16
  let finalCell := Circuit.retain (model := model N) middle middle.canonicalFreshKey
    (.option (.unsignedWord (modulusBits N))) middle.canonicalFreshKey_fresh
  exact (Circuit.referenceFiberSum_execute_seq (environment := (sourceEnvironment input))
    previous finalCell state
    (fun store => weight (store.read (fixedInput base N observed))) left right).trans
      ((Circuit.referenceFiberSum_execute_retain_input (environment := (sourceEnvironment input))
        (Native.Batch.Slots.slotsInput (measurementBits N) observed 16)
        middle.canonicalFreshKey (.option (.unsignedWord (modulusBits N)))
        middle.canonicalFreshKey_fresh (previous.execute (sourceEnvironment input) Reference state)
        weight left right).trans
          (Native.Batch.Slots.allocateSamples_reference (environment := sourceEnvironment
            input) ctx (measurementBits N)
            observed 16 state weight left right))

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch
