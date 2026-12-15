/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Semantics
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Resources
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Count
import all QuantumAlg.Components.GateModel.Algorithm.Resources.Events
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting.QuantumTime

/-! # The paid chronological parity row on the supplied table and mask cells -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeRow

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {wordWidth columns : Nat}

/-- Every low column executes the same fixed full-width native parity program. -/
def rowProgram (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth)) : List (Fin columns) →
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx false
  | [] => .id (model := .quantum AlgorithmGate.model oracles BitWord.model services) ctx
  | index :: rest => (RuntimeParity.program (parity index) temporary
      (RuntimeParity.inputs (table index) measured)).seq
        (rowProgram measured parity temporary table rest)

/-- The actual chronological row record retains every native AND/XOR outcome. -/
def rowRecord (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth)) :
    (indices : List (Fin columns)) → Store ctx → Store ctx ×
      (rowProgram (oracles := oracles) (services := services)
        measured parity temporary table indices).Path
  | [], store => (store, ())
  | index :: rest, store => Circuit.sequenceStoreRecord
      (RuntimeParity.program (parity index) temporary (RuntimeParity.inputs (table index) measured))
      (rowProgram measured parity temporary table rest)
      (RuntimeParity.record (parity index) temporary (RuntimeParity.inputs (table index) measured))
      (rowRecord measured parity temporary table rest) store

/-- The fixed row keeps full Store/history/reference correlations through every real instruction. -/
lemma rowProgram_execute (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))
    (indices : List (Fin columns))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (rowProgram measured parity temporary table indices).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := rowRecord (oracles := oracles) (services := services)
          measured parity temporary table indices entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  induction indices generalizing Reference History with
  | nil =>
      exact (Circuit.execute_id_mapClassical environment Reference state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  | cons index rest ih =>
      exact Circuit.execute_sequenceStoreRecord _ _ environment
        (RuntimeParity.record (parity index) temporary
          (RuntimeParity.inputs (table index) measured))
        (rowRecord measured parity temporary table rest)
        (RuntimeParity.program_execute _ _ _ environment)
        (fun reference history _ current => ih reference current) Reference state

private lemma classicalWeight_seq {model : ExecutionModel} {context : RuntimeCtx model.kind}
    {allocate : Bool} (first second : Circuit model context context allocate)
    (path : (first.seq second).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((first.seq second).resourcePool path) =
      ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (first.resourcePool path.1) +
      ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (second.resourcePool path.2) := by
  simp only [Circuit.resourcePool, Circuit.eventTrace, ResourcePool.ofList_append,
    ResourcePool.weightedCount_add]

/-- Each column pays one clear and twice the complete result width in native operations. -/
lemma rowProgram_classical_weight_le (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))
    (indices : List (Fin columns))
    (path : (rowProgram (oracles := oracles) (services := services)
      measured parity temporary table indices).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((rowProgram (oracles := oracles) (services := services)
        measured parity temporary table indices).resourcePool path) ≤
        indices.length * (2 * wordWidth + 1) := by
  induction indices with
  | nil =>
      dsimp only [rowProgram, Circuit.Path] at path
      cases path
      simp [rowProgram, Circuit.resourcePool, Circuit.eventTrace]
  | cons index rest ih =>
      dsimp only [rowProgram, Circuit.Path] at path
      have tail := ih path.2
      change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (((RuntimeParity.program (oracles := oracles) (services := services)
          (parity index) temporary (RuntimeParity.inputs (table index) measured)).seq
          (rowProgram (oracles := oracles) (services := services)
            measured parity temporary table rest)).resourcePool path) ≤ _
      rw [classicalWeight_seq, RuntimeParity.program_classical_weight]
      simp only [RuntimeParity.inputs, List.length_ofFn, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      omega

/-- The actual clear and full AND/XOR row retain zero quantum duration
while keeping their classical events. -/
lemma rowProgram_quantumTime (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))
    (indices : List (Fin columns))
    (path : (rowProgram (oracles := oracles) (services := services)
      measured parity temporary table indices).Path) :
    (rowProgram (oracles := oracles) (services := services)
      measured parity temporary table indices).depth Resource.Event.quantumDuration path = 0 := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
      dsimp only [rowProgram, Circuit.Path] at path
      change (RuntimeParity.program (oracles := oracles) (services := services)
        (parity index) temporary (RuntimeParity.inputs (table index) measured)).depth
        Resource.Event.quantumDuration path.1 +
          (rowProgram (oracles := oracles) (services := services)
            measured parity temporary table rest).depth Resource.Event.quantumDuration path.2 = 0
      rw [RuntimeParity.program_quantumTime, ih, Nat.zero_add]

/-- Paid native classical parity rows emit no quantum gate coordinates. -/
lemma rowProgram_gate_count (coordinate : AlgorithmGate.Coordinate)
    (measured : CInputRef ctx (.bits wordWidth)) (parity : Fin columns → CWriteRef ctx .bit)
    (temporary : CWriteRef ctx .bit)
    (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth)) (indices : List (Fin columns))
    (path : (rowProgram (oracles := oracles) (services := services)
      measured parity temporary table indices).Path) :
    ResourcePool.count (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (.gate coordinate)
        ((rowProgram measured parity temporary table indices).resourcePool path) = 0 := by
  induction indices with
  | nil =>
      dsimp only [rowProgram, Circuit.Path] at path
      cases path
      simp [rowProgram, Circuit.resourcePool, Circuit.eventTrace]
  | cons index rest ih =>
      dsimp only [rowProgram, Circuit.Path] at path
      change ResourcePool.count
        (model := .quantum AlgorithmGate.model oracles BitWord.model services) (.gate coordinate)
        (((RuntimeParity.program (oracles := oracles) (services := services)
          (parity index) temporary (RuntimeParity.inputs (table index) measured)).seq
            (rowProgram measured parity temporary table rest)).resourcePool path) = 0
      rw [Circuit.resourcePool_count_seq, RuntimeParity.program_gate_count, ih, Nat.zero_add]

/-- The independent exact trace pool of one width-indexed classical parity column. -/
def parityEnvelope (services : ClassicalOracleModel) (width : Nat) :
    ResourcePool (.quantum AlgorithmGate.model .empty BitWord.model services) :=
  ResourcePool.ofList (.classicalOperation (.bit .xor) ::
    (List.replicate width [.classicalOperation (.bit .and),
      .classicalOperation (.bit .xor)]).flatten)

/-- All real classical columns plus the selected native physical feedback allowance. -/
def rowEnvelope (services : ClassicalOracleModel) (width columns : Nat) :
    ResourcePool (.quantum AlgorithmGate.model .empty BitWord.model services) :=
  columns • parityEnvelope services width +
    AlgorithmGate.gateEnvelope BitWord.model services 2 (2 * columns - 1) 0

/-- The real parity program has exactly its independent width-indexed classical pool. -/
lemma rowProgram_pool (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))
    (indices : List (Fin columns))
    (path : (rowProgram (oracles := .empty) (services := services)
      measured parity temporary table indices).Path) :
    (rowProgram measured parity temporary table indices).resourcePool path =
      indices.length • parityEnvelope services wordWidth := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
      dsimp only [rowProgram, Circuit.Path] at path
      change ResourcePool.ofList (_ ++ _) = _
      rw [ResourcePool.ofList_append]
      have first := RuntimeParity.program_eventTrace (oracles := .empty) (services := services)
        (parity index) temporary (RuntimeParity.inputs (table index) measured) path.1
      simp only [RuntimeParity.inputs, List.length_ofFn] at first ⊢
      rw [first]
      change parityEnvelope services wordWidth +
        (rowProgram (oracles := .empty) (services := services)
          measured parity temporary table rest).resourcePool path.2 = _
      rw [ih]
      simp only [List.length_cons, add_nsmul, one_nsmul, parityEnvelope, add_comm]

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeRow
