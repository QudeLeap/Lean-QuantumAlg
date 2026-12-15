/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Native
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Comparison.Program

/-!
# Paid zero testing and negative-threshold preparation

Three actual word instructions reuse one writable word and one writable bit:
subtract the threshold from itself, compare it to the resulting zero, then
subtract the threshold from that same zero word. Every operation is charged
and its actual output value is retained in the chronological path.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Comparison

noncomputable section

open Execution ClassicalRoutines.CounterDispatch

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {width : Nat} {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

private abbrev Model : ExecutionModel :=
  .quantum AlgorithmGate.model oracles BitWord.model services

/-- Read the same actual destination word between the native operations. -/
def preparedRead (negative : CWriteRef ctx (.unsignedWord width)) :
    CInputRef ctx (.unsignedWord width) := .storage negative.toCStorageRef

/-- A real subtraction overwrites the destination with zero for every incoming word. -/
def clearOp (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) :
    ClassicalOp (.product (.unsignedWord width) (.unsignedWord width))
      (.unsignedWord width) ctx ctx :=
  .wordBinary .sub width ctx (.product threshold threshold) negative

/-- A real equality operation writes the tested zero result into the supplied bit cell. -/
def zeroOp (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit) :
    ClassicalOp (.product (.unsignedWord width) (.unsignedWord width)) .bit ctx ctx :=
  .wordBinary .equal width ctx (.product threshold (preparedRead negative)) isZero

/-- Subtract the retained threshold from the actual destination zero in the original direction. -/
def negateOp (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) :
    ClassicalOp (.product (.unsignedWord width) (.unsignedWord width))
      (.unsignedWord width) ctx ctx :=
  .wordBinary .sub width ctx (.product (preparedRead negative) threshold) negative

/-- All three paid instructions run on the original two supplied scratch cells. -/
def prepare (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit) :
    Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  (Native.leaf (clearOp threshold negative)).seq
    ((Native.leaf (zeroOp threshold negative isZero)).seq
      (Native.leaf (negateOp threshold negative)))

/-- The record is computed on each actual intermediate Store, including all overwritten fibers. -/
def prepareRecord (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit) :
    Store ctx → Store ctx × (prepare (oracles := oracles) (services := services)
      threshold negative isZero).Path :=
  let first := Native.leaf (model := Model (oracles := oracles) (services := services))
    (allowAllocation := false) (clearOp threshold negative)
  let second := Native.leaf (model := Model (oracles := oracles) (services := services))
    (allowAllocation := false) (zeroOp threshold negative isZero)
  let last := Native.leaf (model := Model (oracles := oracles) (services := services))
    (allowAllocation := false) (negateOp threshold negative)
  Circuit.sequenceStoreRecord first (second.seq last)
    (Native.step (model := Model (oracles := oracles) (services := services))
      (allowAllocation := false) (clearOp threshold negative))
    (Circuit.sequenceStoreRecord second last
      (Native.step (model := Model (oracles := oracles) (services := services))
        (allowAllocation := false) (zeroOp threshold negative isZero))
      (Native.step (model := Model (oracles := oracles) (services := services))
        (allowAllocation := false) (negateOp threshold negative)))

/-- Preparation keeps every original quantum/reference block and the full actual classical record.
-/
lemma prepare_execute (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (prepare threshold negative isZero).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := prepareRecord (oracles := oracles) (services := services)
          threshold negative isZero entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  let first := Native.leaf (model := Model (oracles := oracles) (services := services))
    (allowAllocation := false) (clearOp threshold negative)
  let second := Native.leaf (model := Model (oracles := oracles) (services := services))
    (allowAllocation := false) (zeroOp threshold negative isZero)
  let last := Native.leaf (model := Model (oracles := oracles) (services := services))
    (allowAllocation := false) (negateOp threshold negative)
  have lastEquation := Circuit.execute_sequenceStoreRecord second last environment
    (Native.step (model := Model (oracles := oracles) (services := services))
      (allowAllocation := false) (zeroOp threshold negative isZero))
    (Native.step (model := Model (oracles := oracles) (services := services))
      (allowAllocation := false) (negateOp threshold negative))
    (fun ref {_} _ part => Native.leaf_execute (model := Model (oracles := oracles)
      (services := services)) (allowAllocation := false)
      (zeroOp threshold negative isZero) environment ref part)
    (fun ref {_} _ part => Native.leaf_execute (model := Model (oracles := oracles)
      (services := services)) (allowAllocation := false)
      (negateOp threshold negative) environment ref part)
  exact Circuit.execute_sequenceStoreRecord first (second.seq last) environment
    (Native.step (model := Model (oracles := oracles) (services := services))
      (allowAllocation := false) (clearOp threshold negative))
    (Circuit.sequenceStoreRecord second last
      (Native.step (model := Model (oracles := oracles) (services := services))
        (allowAllocation := false) (zeroOp threshold negative isZero))
      (Native.step (model := Model (oracles := oracles) (services := services))
        (allowAllocation := false) (negateOp threshold negative)))
    (fun ref {_} _ part => Native.leaf_execute (model := Model (oracles := oracles)
      (services := services)) (allowAllocation := false)
      (clearOp threshold negative) environment ref part)
    lastEquation Reference state

/-- Every path pays the same original-width subtraction, equality and subtraction in order. -/
lemma prepare_events (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit)
    (path : (prepare (oracles := oracles) (services := services)
      threshold negative isZero).Path) :
    (prepare threshold negative isZero).eventTrace path =
      [.classicalOperation (BitWord.selectedCoordinate
        (execution := Model (oracles := oracles) (services := services)) (.wordBinary .sub width)),
       .classicalOperation (BitWord.selectedCoordinate
        (execution := Model (oracles := oracles) (services := services))
          (.wordBinary .equal width)),
       .classicalOperation (BitWord.selectedCoordinate
        (execution := Model (oracles := oracles) (services := services))
          (.wordBinary .sub width))] := by
  change (Native.leaf (model := Model (oracles := oracles) (services := services))
      (allowAllocation := false) (clearOp threshold negative)).eventTrace path.1 ++
    ((Native.leaf (model := Model (oracles := oracles) (services := services))
      (allowAllocation := false) (zeroOp threshold negative isZero)).eventTrace path.2.1 ++
      (Native.leaf (model := Model (oracles := oracles) (services := services))
        (allowAllocation := false) (negateOp threshold negative)).eventTrace path.2.2) = _
  rw [Native.leaf_eventTrace, Native.leaf_eventTrace, Native.leaf_eventTrace]
  rfl

/-- Three actual leaves and their two sequence nodes are all stored in this syntax. -/
lemma prepare_size (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit) :
    (prepare (oracles := oracles) (services := services) threshold negative isZero).size = 5 := rfl

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Comparison
