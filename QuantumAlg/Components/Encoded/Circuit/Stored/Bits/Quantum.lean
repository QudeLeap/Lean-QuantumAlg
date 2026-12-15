/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits.Resources
import all QuantumAlg.Core.Execution.Time

/-! # Native gate and time bounds of the actual paid stored-bit schedule -/

namespace QuantumAlg.EncodedBit.StoredBits

noncomputable section

open QuantumAlg Execution

variable {n : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (native : Fin n → UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
  (input : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)

private lemma instruction_gate_count {source result : CShape}
    (op : ClassicalOp source result ctx ctx) (coordinate : AlgorithmGate.Coordinate)
    (path : (BitWord.instruction (execution := model services) op).Path) :
    ResourcePool.count (model := model services) (.gate coordinate)
      ((BitWord.instruction (execution := model services) op).resourcePool path) = 0 := by
  change ResourcePool.count (model := model services) (.gate coordinate)
    (ResourcePool.singleton (model := model services) (.classicalOperation _)) = 0
  simp

private lemma unitary_gate_count
    (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (coordinate : AlgorithmGate.Coordinate) (path : Unit) :
    ResourcePool.count (model := model services) (.gate coordinate)
      ((Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := true) body).resourcePool path) =
      ResourcePool.count (model := model services) (.gate coordinate)
        (body.eventCost BitWord.model services) := by
  change ResourcePool.count (model := model services) (.gate coordinate)
    (ResourcePool.ofList (body.eventTrace BitWord.model services)) = _
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost body BitWord.model services]

/-- A real copy adds no quantum gate; each real arm has its own native count. -/
lemma bitCode_gate_count_le (coordinate : AlgorithmGate.Coordinate) (limit : Nat)
    (bounded : ∀ index, ResourcePool.count (model := model services) (.gate coordinate)
      ((native index).eventCost BitWord.model services) ≤ limit)
    (position : Fin n)
    (path : (bitCode (services := services) native input scratch position).Path) :
    ResourcePool.count (model := model services) (.gate coordinate)
      ((bitCode native input scratch position).resourcePool path) ≤ limit := by
  unfold bitCode at path ⊢
  rw [Circuit.resourcePool_count_seq, instruction_gate_count, zero_add]
  cases path.2 with
  | inl child =>
      exact (unitary_gate_count (ctx := ctx) (services := services)
        (native position) coordinate child).trans_le (bounded position)
  | inr child =>
      change 0 ≤ limit
      exact Nat.zero_le _

/-- Every public list position contributes at most its own fixed arm's quantum gates. -/
lemma loadCode_gate_count_le (coordinate : AlgorithmGate.Coordinate) (limit : Nat)
    (bounded : ∀ index, ResourcePool.count (model := model services) (.gate coordinate)
      ((native index).eventCost BitWord.model services) ≤ limit)
    (positions : List (Fin n))
    (path : (loadCode (services := services) native input scratch positions).Path) :
    ResourcePool.count (model := model services) (.gate coordinate)
      ((loadCode native input scratch positions).resourcePool path) ≤
        positions.length * limit := by
  induction positions with
  | nil =>
      exact (unitary_gate_count (ctx := ctx) (services := services)
        (UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout)
        coordinate path).trans_le (by
          rw [UnitaryCircuit.unitaryCircuit_event_count_classical_context]
          simp only [UnitaryCircuit.identity_eventCost, ResourcePool.count_zero,
            List.length_nil, Nat.zero_mul, le_refl])
  | cons position rest ih =>
      change ((bitCode (services := services) native input scratch position).seq
        (loadCode native input scratch rest)).Path at path
      change ResourcePool.count (model := model services) (.gate coordinate)
        (((bitCode native input scratch position).seq
          (loadCode native input scratch rest)).resourcePool path) ≤ _
      rw [Circuit.resourcePool_count_seq]
      calc
        _ ≤ limit + rest.length * limit := Nat.add_le_add
          (bitCode_gate_count_le native input scratch coordinate limit bounded position path.1)
          (ih path.2)
        _ = (position :: rest).length * limit := by
          simp only [List.length_cons, Nat.add_mul, one_mul]
          omega

/-- Both actual scratch clears have zero quantum gate count. -/
lemma code_gate_count_le (coordinate : AlgorithmGate.Coordinate) (limit : Nat)
    (bounded : ∀ index, ResourcePool.count (model := model services) (.gate coordinate)
      ((native index).eventCost BitWord.model services) ≤ limit)
    (path : (code (services := services) native input scratch).Path) :
    ResourcePool.count (model := model services) (.gate coordinate)
      ((code native input scratch).resourcePool path) ≤ n * limit := by
  unfold code at path ⊢
  rw [Circuit.resourcePool_count_seq, instruction_gate_count, zero_add,
    Circuit.resourcePool_count_seq, instruction_gate_count, add_zero]
  simpa only [List.length_finRange] using
    loadCode_gate_count_le native input scratch coordinate limit bounded
      (List.finRange n) path.2.1

private lemma unitary_time_le
    (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) (path : Unit) :
    (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := true) body).quantumTime path ≤
        body.evaluatedEventDepth (fun _ => 1) := by
  refine (Circuit.quantumTime_le_unitDepth
    (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := true) body) path).trans_eq ?_
  exact UnitaryCircuit.unitaryCircuit_unit_depth_classical_context body BitWord.model services

private lemma quantumTime_sequence
    (first second : Circuit (model services) ctx ctx) (path : (first.seq second).Path) :
    (first.seq second).quantumTime path =
      first.quantumTime path.1 + second.quantumTime path.2 := by
  rcases path with ⟨left, right⟩
  exact Circuit.quantumTime_seq first second left right

/-- The copy has no quantum duration, and the identity arm has none. -/
lemma bitCode_quantumTime_le (limit : Nat)
    (bounded : ∀ index, (native index).evaluatedEventDepth (fun _ => 1) ≤ limit)
    (position : Fin n)
    (path : (bitCode (services := services) native input scratch position).Path) :
    (bitCode native input scratch position).quantumTime path ≤ limit := by
  unfold bitCode at path ⊢
  rw [quantumTime_sequence]
  have copied : (BitWord.instruction (execution := model services)
      (readOp input scratch position)).quantumTime path.1 = 0 :=
    Circuit.quantumTime_classical _ _
  rw [copied, zero_add]
  cases path.2 with
  | inl child =>
      exact (unitary_time_le (ctx := ctx) (services := services)
        (native position) child).trans (bounded position)
  | inr child =>
      exact (unitary_time_le (ctx := ctx) (services := services)
        (UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout) child).trans
          (by simp only [UnitaryCircuit.evaluatedEventDepth_identity]; exact Nat.zero_le _)

/-- The actual sequential dependencies sum the durations of the selected native arms. -/
lemma loadCode_quantumTime_le (limit : Nat)
    (bounded : ∀ index, (native index).evaluatedEventDepth (fun _ => 1) ≤ limit)
    (positions : List (Fin n))
    (path : (loadCode (services := services) native input scratch positions).Path) :
    (loadCode native input scratch positions).quantumTime path ≤
      positions.length * limit := by
  induction positions with
  | nil =>
      exact (unitary_time_le (ctx := ctx) (services := services)
        (UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout) path).trans_eq
          (by simp only [UnitaryCircuit.evaluatedEventDepth_identity,
            List.length_nil, Nat.zero_mul])
  | cons position rest ih =>
      change ((bitCode (services := services) native input scratch position).seq
        (loadCode native input scratch rest)).Path at path
      change ((bitCode native input scratch position).seq
        (loadCode native input scratch rest)).quantumTime path ≤ _
      rw [quantumTime_sequence]
      calc
        _ ≤ limit + rest.length * limit := Nat.add_le_add
          (bitCode_quantumTime_le native input scratch limit bounded position path.1)
          (ih path.2)
        _ = (position :: rest).length * limit := by
          simp only [List.length_cons, Nat.add_mul, one_mul]
          omega

/-- Both actual scratch clears remain paid classical instructions with zero quantum duration. -/
lemma code_quantumTime_le (limit : Nat)
    (bounded : ∀ index, (native index).evaluatedEventDepth (fun _ => 1) ≤ limit)
    (path : (code (services := services) native input scratch).Path) :
    (code native input scratch).quantumTime path ≤ n * limit := by
  unfold code at path ⊢
  rw [quantumTime_sequence, quantumTime_sequence]
  have first : (BitWord.instruction (execution := model services)
      (clearOp scratch)).quantumTime path.1 = 0 := Circuit.quantumTime_classical _ _
  have last : (BitWord.instruction (execution := model services)
      (clearOp scratch)).quantumTime path.2.2 = 0 := Circuit.quantumTime_classical _ _
  rw [first, last, zero_add, add_zero]
  simpa only [List.length_finRange] using
    loadCode_quantumTime_le native input scratch limit bounded (List.finRange n) path.2.1

end

end QuantumAlg.EncodedBit.StoredBits
