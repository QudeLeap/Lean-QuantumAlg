/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Core.Execution.Trace.Boundary

/-! # Actual charged copy and clear instructions in the fixed stored-bit schedule -/

namespace QuantumAlg.EncodedBit.StoredBits

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec BinaryLabelEncoding

variable {n : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (native : Fin n → UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
  (input : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)

private lemma pure_classical_weight
    (program : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) (path : Unit) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := true) program).resourcePool path) = 0 := by
  change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    (ResourcePool.ofList (program.eventTrace BitWord.model services)) = 0
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost program BitWord.model services]
  apply ResourcePool.weightedCount_eq_zero_of_mem
  intro event present
  cases event with
  | classicalOperation coordinate =>
      have absent := UnitaryCircuit.unitaryCircuit_event_count_classical_context
        program BitWord.model services (.classicalOperation coordinate)
      exact False.elim ((Multiset.count_eq_zero.mp absent) present)
  | _ => rfl

private lemma classicalWeight_seq (first second : Circuit (model services) ctx ctx)
    (path : (first.seq second).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((first.seq second).resourcePool path) =
      ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (first.resourcePool path.1) +
      ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (second.resourcePool path.2) := by
  simp only [Circuit.resourcePool, Circuit.eventTrace, ResourcePool.ofList_append,
    ResourcePool.weightedCount_add]

/-- A real source bit copy is paid even on the identity quantum arm. -/
lemma bitCode_classical_weight (position : Fin n)
    (path : (bitCode (services := services) native input scratch
      position).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((bitCode native input scratch position).resourcePool path) = 1 := by
  unfold bitCode at path ⊢
  rw [classicalWeight_seq]
  have copied : ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((BitWord.instruction (execution := model services)
        (readOp input scratch position)).resourcePool path.1) = 1 := rfl
  rw [copied]
  cases path.2 with
  | inl child =>
      change 1 + ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        ((Circuit.unitary (ctx := ctx) (operations := BitWord.model)
          (classicalOracles := services) (allowAllocation := true)
          (native position)).resourcePool child) = 1
      rw [pure_classical_weight]
  | inr child =>
      change 1 + ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        ((Circuit.unitary (ctx := ctx) (operations := BitWord.model)
          (classicalOracles := services) (allowAllocation := true)
          (UnitaryCircuit.identity AlgorithmGate.model .empty
            ctx.quantumLayout)).resourcePool child) = 1
      rw [pure_classical_weight]

/-- Every declared public source position is charged exactly once. -/
lemma loadCode_classical_weight (positions : List (Fin n))
    (path : (loadCode (services := services) native input scratch
      positions).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((loadCode native input scratch positions).resourcePool path) =
        positions.length := by
  induction positions with
  | nil =>
      exact pure_classical_weight
        (UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout) path
  | cons position rest ih =>
      change ((bitCode native input scratch position).seq
        (loadCode native input scratch rest)).Path at path
      change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (((bitCode native input scratch position).seq
          (loadCode native input scratch rest)).resourcePool path) = _
      rw [classicalWeight_seq, bitCode_classical_weight, ih]
      simp only [List.length_cons]
      omega

/-- Full initialized and cleaned loading pays n copies and both actual self-XOR instructions. -/
lemma code_classical_weight
    (path : (code (services := services) native input scratch).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code native input scratch).resourcePool path) = n + 2 := by
  unfold code at path ⊢
  rw [classicalWeight_seq, classicalWeight_seq, loadCode_classical_weight,
    List.length_finRange]
  change 1 + (n + 1) = n + 2
  omega

end

end QuantumAlg.EncodedBit.StoredBits
