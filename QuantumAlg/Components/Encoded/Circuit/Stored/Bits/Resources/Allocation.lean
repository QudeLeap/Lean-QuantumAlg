/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Resources
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting.QuantumTime

/-! # Actual stored-bit time and classical cost for either allocation permission -/

namespace QuantumAlg.EncodedBit.StoredBits.Allocation
noncomputable section
open Execution
variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {n : Nat}
  {allowAllocation : Bool}
  (native : Fin n → UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
  (input : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)

lemma bit_classical_weight (index : Fin n)
    (path : (bitCode (services := services) native input scratch index
      (allowAllocation := allowAllocation)).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((bitCode (services := services) native input scratch index
        (allowAllocation := allowAllocation)).resourcePool path) = 1 := by
  unfold bitCode at path ⊢
  rw [StoredWordInput.classicalWeight_seq]
  have copied : ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((BitWord.instruction (execution := model services) (allowAllocation := allowAllocation)
        (readOp input scratch index)).resourcePool path.1) = 1 := rfl
  rw [copied]
  cases choice : path.2 with
  | inl actual =>
      change 1 + ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        ((Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
          (allowAllocation := allowAllocation) (native index)).resourcePool actual) = 1
      rw [StoredWordInput.pure_classical_weight, Nat.add_zero]
  | inr actual =>
      change 1 + ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        ((Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
          (allowAllocation := allowAllocation)
          (UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout)).resourcePool
            actual) = 1
      rw [StoredWordInput.pure_classical_weight, Nat.add_zero]

lemma load_classical_weight (positions : List (Fin n))
    (path : (loadCode (services := services) native input scratch positions
      (allowAllocation := allowAllocation)).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((loadCode (services := services) native input scratch positions
        (allowAllocation := allowAllocation)).resourcePool path) = positions.length := by
  induction positions with
  | nil => exact StoredWordInput.pure_classical_weight _ path
  | cons index rest ih =>
      change ((bitCode native input scratch index (allowAllocation := allowAllocation)).seq
        (loadCode native input scratch rest (allowAllocation := allowAllocation))).Path at path
      change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (((bitCode native input scratch index (allowAllocation := allowAllocation)).seq
          (loadCode native input scratch rest (allowAllocation := allowAllocation))).resourcePool
            path) = _
      rw [StoredWordInput.classicalWeight_seq, bit_classical_weight, ih, List.length_cons]
      omega

lemma code_classical_weight
    (path : (code (services := services) native input scratch
      (allowAllocation := allowAllocation)).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code (services := services) native input scratch
        (allowAllocation := allowAllocation)).resourcePool path) = n + 2 := by
  unfold code at path ⊢
  rw [StoredWordInput.classicalWeight_seq, StoredWordInput.classicalWeight_seq,
    load_classical_weight, List.length_finRange]
  change 1 + (n + 1) = n + 2
  omega

lemma native_quantumTime_le
    (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (path : (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := allowAllocation) body).Path) :
    (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := allowAllocation) body).quantumTime path ≤
        body.evaluatedEventDepth (fun _ => 1) := by
  change DepthExpr.depthEval Resource.Event.quantumDuration
    (body.eventDepth BitWord.model services) ≤ _
  rw [UnitaryCircuit.unitaryCircuit_quantumDuration_eq_unit_depth,
    UnitaryCircuit.unitaryCircuit_unit_depth_classical_context]

lemma bit_quantumTime_le (limit : Nat)
    (bounded : ∀ index, (native index).evaluatedEventDepth (fun _ => 1) ≤ limit) (index : Fin n)
    (path : (bitCode (services := services) native input scratch index
      (allowAllocation := allowAllocation)).Path) :
    (bitCode (services := services) native input scratch index
      (allowAllocation := allowAllocation)).quantumTime path ≤ limit := by
  unfold bitCode at path ⊢
  rcases path with ⟨read, choice⟩
  rw [Circuit.quantumTime_seq]
  change 0 + _ ≤ limit
  rw [Nat.zero_add]
  cases choice with
  | inl actual => exact (native_quantumTime_le _ actual).trans (bounded index)
  | inr actual => exact Nat.zero_le _

lemma load_quantumTime_le (limit : Nat)
    (bounded : ∀ index, (native index).evaluatedEventDepth (fun _ => 1) ≤ limit)
    (positions : List (Fin n))
    (path : (loadCode (services := services) native input scratch positions
      (allowAllocation := allowAllocation)).Path) :
    (loadCode (services := services) native input scratch positions
      (allowAllocation := allowAllocation)).quantumTime path ≤ positions.length * limit := by
  induction positions with
  | nil => exact Nat.zero_le _
  | cons index rest ih =>
      change ((bitCode native input scratch index (allowAllocation := allowAllocation)).seq
        (loadCode native input scratch rest (allowAllocation := allowAllocation))).Path at path
      change ((bitCode native input scratch index (allowAllocation := allowAllocation)).seq
        (loadCode native input scratch rest (allowAllocation := allowAllocation))).quantumTime
          path ≤ _
      rcases path with ⟨firstPath, remainingPath⟩
      rw [Circuit.quantumTime_seq]
      have first := bit_quantumTime_le native input scratch limit bounded index firstPath
      have remaining := ih remainingPath
      rw [List.length_cons, Nat.succ_mul]
      omega

lemma code_quantumTime_le (limit : Nat)
    (bounded : ∀ index, (native index).evaluatedEventDepth (fun _ => 1) ≤ limit)
    (path : (code (services := services) native input scratch
      (allowAllocation := allowAllocation)).Path) :
    (code (services := services) native input scratch
      (allowAllocation := allowAllocation)).quantumTime path ≤ n * limit := by
  unfold code at path ⊢
  rcases path with ⟨initial, loaded, final⟩
  rw [Circuit.quantumTime_seq, Circuit.quantumTime_seq]
  change 0 + (_ + 0) ≤ _
  rw [Nat.zero_add, Nat.add_zero]
  simpa only [List.length_finRange] using
    load_quantumTime_le native input scratch limit bounded (List.finRange n) loaded
end
end QuantumAlg.EncodedBit.StoredBits.Allocation
