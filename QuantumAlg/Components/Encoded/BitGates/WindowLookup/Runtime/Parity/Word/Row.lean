/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Correspondence
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Resources
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Row.Program
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Chronological word-parity rows with the actual original output references -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Registers

open Execution ClassicalWorkspace

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {ctx outer : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {extra : Nat} {columns : Nat} (regs : Registers extra ctx)
  (parity : Fin columns → CWriteRef ctx .bit)
  (temporary : CWriteRef ctx .bit) (table : Fin columns → CInputRef ctx (.unsignedWord (extra + 3)))

private def empty : Block ctx oracles services where
  code := .id (model := Model oracles services) ctx
  record := fun store => (store, ())
  executes := by
    intro environment reference history _ state
    refine (Circuit.execute_id_mapClassical (allowAllocation := false)
      environment reference state).trans ?_
    exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The same two scratch outputs are reused at every position. -/
def row : List (Fin columns) → Block ctx oracles services
  | [] => empty
  | index :: rest =>
    (regs.program (table index) (parity index) temporary).seq
      (row rest)

lemma row_size (indices : List (Fin columns)) :
    (regs.row (oracles := oracles) (services := services)
      parity temporary table indices).code.size = 1 + indices.length * (10 + 4 * passes extra) := by
  induction indices with
  | nil => rw [List.length_nil, Nat.zero_mul]; rfl
  | cons index rest ih =>
    change ((regs.program (oracles := oracles) (services := services)
      (table index) (parity index) temporary).code.seq
        (regs.row parity temporary table rest).code).size = _
    rw [Circuit.circuit_seq_size, program_size, ih, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

variable (indices : List (Fin columns)) (path : (regs.row (oracles := oracles)
  (services := services) parity temporary table indices).code.Path)

lemma row_quantumTime :
    (regs.row parity temporary table indices).code.quantumTime path = 0 := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
    change (regs.program (oracles := oracles) (services := services)
      (table index) (parity index) temporary).code.quantumTime path.1 +
        (regs.row parity temporary table rest).code.quantumTime path.2 = _
    rw [program_quantumTime, ih, Nat.zero_add]

/-- The complete ordered list determines every resource coordinate of the row. -/
lemma row_resourcePool :
    (regs.row parity temporary table indices).code.resourcePool path =
      indices.length • ResourcePool.ofList (events extra) := by
  induction indices with
  | nil => rw [List.length_nil, zero_smul]; rfl
  | cons index rest ih =>
    change ResourcePool.ofList
      ((regs.program (oracles := oracles) (services := services)
        (table index) (parity index) temporary).code.eventTrace path.1 ++
        (regs.row parity temporary table rest).code.eventTrace path.2) = _
    rw [ResourcePool.ofList_append, program_eventTrace]
    change ResourcePool.ofList (events extra) +
      (regs.row parity temporary table rest).code.resourcePool path.2 = _
    rw [ih, List.length_cons, succ_nsmul, add_comm]

lemma row_classical_weight :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((regs.row parity temporary table indices).code.resourcePool path) =
        indices.length * (5 + 2 * passes extra) := by
  rw [row_resourcePool, ResourcePool.weightedCount_nsmul, events_classical_weight]

lemma row_count_zero (event : Resource.Event (Model oracles services))
    (other : ∀ coordinate, event ≠ .classicalOperation coordinate) :
    ResourcePool.count event
      ((regs.row parity temporary table indices).code.resourcePool path) = 0 := by
  rw [row_resourcePool, ResourcePool.count_nsmul, events_count_zero extra event other, Nat.mul_zero]

variable {regs} {lift : Transport outer ctx} {measured : CInputRef outer (.bits (extra + 3))}
  {caller : Store outer} {store : Store ctx}

/-- The projected complete row agrees with every old caller word, including the temporary bit. -/
lemma Agreement.row (agree : regs.Agreement lift measured caller store)
    (fresh : regs.Fresh lift) (output : Fin columns → CWriteRef outer .bit)
    (temp : CWriteRef outer .bit)
    (source : Fin columns → CInputRef outer (.unsignedWord (extra + 3)))
    (positions : List (Fin columns)) :
    regs.Agreement lift measured
      (RuntimeRow.rowRecord (oracles := oracles) (services := services) measured output
        temp source positions caller).1
      ((regs.row (oracles := oracles) (services := services) (fun i => lift.liftWrite (output i))
        (lift.liftWrite temp) (fun i => lift.liftInput (source i)) positions).record store).1 := by
  induction positions generalizing caller store with
  | nil => exact agree
  | cons index rest ih =>
    have next := agree.program (oracles := oracles) (services := services)
      fresh (source index) (output index) temp
    rw [← RuntimeParity.record_store (oracles := oracles) (services := services)] at next
    exact ih next

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Registers
