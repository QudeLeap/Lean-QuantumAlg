/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Program
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Execution.Time

/-! # Exact native event order, syntax size and quantum duration of one word parity -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Registers

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {extra : Nat} (regs : Registers extra ctx) (table : CInputRef ctx (.unsignedWord (extra + 3)))
  (parity temporary : CWriteRef ctx .bit)

def stageEvents (extra n : Nat) : List (Resource.Event (Model oracles services)) :=
  [.classicalOperation (.wordBinary .bitAnd (extra + 3)),
    .classicalOperation (.wordUnary .shiftRight (extra + 3)),
    .classicalOperation (.wordBinary .bitXor (extra + 3))] ++
  (List.replicate n [.classicalOperation (.wordBinary .quotient (extra + 3)),
    .classicalOperation (.wordBinary .bitXor (extra + 3))]).flatten

/-- This ordered ledger includes the final two writes even on coincident outputs. -/
def events (extra : Nat) : List (Resource.Event (Model oracles services)) :=
  stageEvents extra (passes extra) ++
  [.classicalOperation (.bit .copy), .classicalOperation (.bit .xor)]

private lemma stages_size (n : Nat) (le : n ≤ passes extra) :
    (regs.stages (oracles := oracles) (services := services) table n le).code.size =
      5 + 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1 + (regs.stages (oracles := oracles) (services := services)
      table n (by omega)).code.size + 3 = _
    rw [ih]
    omega

lemma program_size :
    (regs.program (oracles := oracles) (services := services) table parity temporary).code.size =
      9 + 4 * passes extra := by
  change 1 + (regs.stages (oracles := oracles) (services := services)
    table (passes extra) le_rfl).code.size + 3 = _
  rw [stages_size]
  omega

private lemma stages_eventTrace (n : Nat) (le : n ≤ passes extra)
    (path : (regs.stages (oracles := oracles) (services := services) table n le).code.Path) :
    (regs.stages table n le).code.eventTrace path = stageEvents extra n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (regs.stages (oracles := oracles) (services := services)
      table n (by omega)).code.eventTrace path.1 ++
        (regs.reduce ⟨n, le⟩).code.eventTrace path.2 = _
    rw [ih]
    unfold stageEvents
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, List.append_assoc]
    rfl

private lemma stages_quantumTime (n : Nat) (le : n ≤ passes extra)
    (path : (regs.stages (oracles := oracles) (services := services) table n le).code.Path) :
    (regs.stages table n le).code.quantumTime path = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (by omega) path.1

variable (path : (regs.program (oracles := oracles) (services := services)
  table parity temporary).code.Path)

lemma program_eventTrace :
    (regs.program table parity temporary).code.eventTrace path = events extra := by
  change (regs.stages (oracles := oracles) (services := services)
    table (passes extra) le_rfl).code.eventTrace path.1 ++
      (regs.finish parity temporary).code.eventTrace path.2 = _
  rw [stages_eventTrace]
  rfl

lemma program_quantumTime :
    (regs.program table parity temporary).code.quantumTime path = 0 :=
  stages_quantumTime regs table _ _ path.1

lemma events_classical_weight (extra : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (ResourcePool.ofList (events (oracles := oracles) (services := services) extra)) =
        5 + 2 * passes extra := by
  rw [ResourcePool.weightedCount_ofList]
  simp [events, stageEvents, List.map_flatten, List.sum_flatten,
    Resource.Event.classicalOperationWeight]
  omega

lemma events_count_zero (extra : Nat) (event : Resource.Event (Model oracles services))
    (other : ∀ coordinate, event ≠ .classicalOperation coordinate) :
    ResourcePool.count event (ResourcePool.ofList (events extra)) = 0 := by
  rw [ResourcePool.count_ofList, List.count_eq_zero]
  simp [events, stageEvents, other]

lemma program_classical_weight :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((regs.program table parity temporary).code.resourcePool path) =
        5 + 2 * passes extra := by
  rw [Circuit.resourcePool, program_eventTrace, events_classical_weight]

lemma program_count_zero (event : Resource.Event (Model oracles services))
    (other : ∀ coordinate, event ≠ .classicalOperation coordinate) :
    ResourcePool.count event
      ((regs.program table parity temporary).code.resourcePool path) = 0 := by
  rw [Circuit.resourcePool, program_eventTrace, events_count_zero extra event other]

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Registers
