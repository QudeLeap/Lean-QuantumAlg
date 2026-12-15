/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Core.Execution.Trace.Boundary

/-! # Actual charged copy and clear instructions in the fixed ambient word loader -/

namespace QuantumAlg.EncodedBit.StoredWordInput

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec BinaryLabelEncoding

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {n : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : EncodedBit.Word encoding n)
  (input : CInputRef ctx (.unsignedWord n)) (scratch : CWriteRef ctx .bit)

private lemma pure_classical_weight {allowAllocation : Bool}
    (program : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) (path : Unit) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := allowAllocation) program).resourcePool path) = 0 := by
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

private lemma classicalWeight_seq {allowAllocation : Bool} (first second : Circuit (model services)
    ctx ctx allowAllocation)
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
    (path : (bitCode (services := services) physical sameWires target input scratch
      position).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((bitCode physical sameWires target input scratch position).resourcePool path) = 1 := by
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
          (nativeAt physical sameWires [.x (target.bit position)])).resourcePool child) = 1
      rw [pure_classical_weight]
  | inr child =>
      change 1 + ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        ((Circuit.unitary (ctx := ctx) (operations := BitWord.model)
          (classicalOracles := services) (allowAllocation := true)
          (nativeAt physical sameWires [])).resourcePool child) = 1
      rw [pure_classical_weight]

/-- Every declared public source position is charged exactly once. -/
lemma loadCode_classical_weight (positions : List (Fin n))
    (path : (loadCode (services := services) physical sameWires target input scratch
      positions).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((loadCode physical sameWires target input scratch positions).resourcePool path) =
        positions.length := by
  induction positions with
  | nil => exact pure_classical_weight (nativeAt physical sameWires []) path
  | cons position rest ih =>
      change ((bitCode physical sameWires target input scratch position).seq
        (loadCode physical sameWires target input scratch rest)).Path at path
      change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (((bitCode physical sameWires target input scratch position).seq
          (loadCode physical sameWires target input scratch rest)).resourcePool path) = _
      rw [classicalWeight_seq, bitCode_classical_weight, ih]
      simp only [List.length_cons]
      omega

/-- Full initialized and cleaned loading pays n copies and both actual self-XOR instructions. -/
lemma code_classical_weight
    (path : (code (services := services) physical sameWires target input scratch).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code physical sameWires target input scratch).resourcePool path) = n + 2 := by
  unfold code at path ⊢
  rw [classicalWeight_seq, classicalWeight_seq, loadCode_classical_weight,
    List.length_finRange]
  change 1 + (n + 1) = n + 2
  omega

/-- The true child emits exactly one actual X; the false child emits none. -/
lemma bitCode_native_counts (position : Fin n)
    (path : (bitCode (services := services) physical sameWires target input scratch
      position).Path) :
    ResourcePool.count (model := model services) (.gate .toffoli)
        ((bitCode physical sameWires target input scratch position).resourcePool path) = 0 ∧
      ResourcePool.count (model := model services) (.gate .cnot)
        ((bitCode physical sameWires target input scratch position).resourcePool path) = 0 ∧
      ResourcePool.count (model := model services) (.gate .singleQubit)
        ((bitCode physical sameWires target input scratch position).resourcePool path) =
          (match path.2 with | Sum.inl _ => 1 | Sum.inr _ => 0) := by
  unfold bitCode at path ⊢
  rcases path with ⟨copied, chosen⟩
  cases chosen <;> exact ⟨rfl, rfl, rfl⟩

/-- Both real scratch clears have zero quantum gate charge. -/
lemma clearOp_native_counts
    (path : (BitWord.instruction (execution := model services) (clearOp scratch)).Path) :
    ResourcePool.count (model := model services) (.gate .toffoli)
        ((BitWord.instruction (execution := model services)
          (clearOp scratch)).resourcePool path) = 0 ∧
      ResourcePool.count (model := model services) (.gate .cnot)
        ((BitWord.instruction (execution := model services)
          (clearOp scratch)).resourcePool path) = 0 ∧
      ResourcePool.count (model := model services) (.gate .singleQubit)
        ((BitWord.instruction (execution := model services) (clearOp scratch)).resourcePool path) =
          0 := ⟨rfl, rfl, rfl⟩

end

end QuantumAlg.EncodedBit.StoredWordInput
