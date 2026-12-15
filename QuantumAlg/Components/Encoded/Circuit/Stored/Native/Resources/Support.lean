/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Execution
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting

/-! # Actual stored-native events exclude measurements, preparations and service queries -/

namespace QuantumAlg.EncodedBit.StoredNative.NonNative
noncomputable section
open Execution
variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {allowAllocation : Bool}
  (focus : Resource.Event (StoredBits.model services))
  (noGate : ∀ coordinate, focus ≠ .gate coordinate)
  (noClassical : ∀ coordinate, focus ≠ .classicalOperation coordinate)

include noGate noClassical

lemma unitary_count_zero (program : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (path : (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := allowAllocation) program).Path) :
    ResourcePool.count focus ((Circuit.unitary (operations := BitWord.model)
      (classicalOracles := services) (allowAllocation := allowAllocation) program).resourcePool
        path) = 0 := by
  change ResourcePool.count focus (ResourcePool.ofList
    (program.eventTrace BitWord.model services)) = 0
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost program BitWord.model services,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context]
  cases focus with
  | gate coordinate => exact False.elim (noGate coordinate rfl)
  | classicalOperation coordinate => exact False.elim (noClassical coordinate rfl)
  | oracle coordinate => cases coordinate
  | classicalQuery _ | preparation _ | measurement _ => rfl

omit noGate in
lemma instruction_count_zero {input output : CShape} (op : ClassicalOp input output ctx ctx)
    (path : (BitWord.instruction (execution := StoredBits.model services)
      (allowAllocation := allowAllocation) op).Path) :
    ResourcePool.count focus ((BitWord.instruction (execution := StoredBits.model services)
      (allowAllocation := allowAllocation) op).resourcePool path) = 0 := by
  change ResourcePool.count focus (ResourcePool.singleton (.classicalOperation _)) = 0
  exact ResourcePool.count_singleton_of_ne (noClassical _) 1

variable {n : Nat}
  (native : Fin n → UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
  (inputs : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)

lemma bit_count_zero (index : Fin n)
    (path : (StoredBits.bitCode (services := services) native inputs scratch index
      (allowAllocation := allowAllocation)).Path) :
    ResourcePool.count focus ((StoredBits.bitCode (services := services) native inputs scratch
      index (allowAllocation := allowAllocation)).resourcePool path) = 0 := by
  unfold StoredBits.bitCode at path ⊢
  rw [Circuit.resourcePool_count_seq, instruction_count_zero focus noClassical, Nat.zero_add]
  cases path.2 with
  | inl child => exact unitary_count_zero focus noGate noClassical _ child
  | inr child => exact unitary_count_zero focus noGate noClassical _ child

lemma load_count_zero (positions : List (Fin n))
    (path : (StoredBits.loadCode (services := services) native inputs scratch positions
      (allowAllocation := allowAllocation)).Path) :
    ResourcePool.count focus ((StoredBits.loadCode (services := services) native inputs scratch
      positions (allowAllocation := allowAllocation)).resourcePool path) = 0 := by
  induction positions with
  | nil => exact unitary_count_zero focus noGate noClassical _ path
  | cons index rest ih =>
      change ((StoredBits.bitCode native inputs scratch index
        (allowAllocation := allowAllocation)).seq
          (StoredBits.loadCode native inputs scratch rest
            (allowAllocation := allowAllocation))).Path at path
      change ResourcePool.count focus
        (((StoredBits.bitCode native inputs scratch index
          (allowAllocation := allowAllocation)).seq
            (StoredBits.loadCode native inputs scratch rest
              (allowAllocation := allowAllocation))).resourcePool path) = 0
      rw [Circuit.resourcePool_count_seq, bit_count_zero focus noGate noClassical, ih,
        Nat.zero_add]

lemma bits_count_zero
    (path : (StoredBits.code (services := services) native inputs scratch
      (allowAllocation := allowAllocation)).Path) :
    ResourcePool.count focus ((StoredBits.code (services := services) native inputs scratch
      (allowAllocation := allowAllocation)).resourcePool path) = 0 := by
  unfold StoredBits.code at path ⊢
  rw [Circuit.resourcePool_count_seq, Circuit.resourcePool_count_seq,
    instruction_count_zero focus noClassical, instruction_count_zero focus noClassical,
    load_count_zero focus noGate noClassical, Nat.zero_add, Nat.add_zero]

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  (physical : QubitLayout encoding.width)
  (same : physical.toQuantum.wires = ctx.quantumLayout.wires)

lemma atom_count_zero (chunk : Chunk encoding n)
    (path : (atomCode (services := services) physical same inputs scratch chunk
      (allowAllocation := allowAllocation)).Path) :
    ResourcePool.count focus ((atomCode (services := services) physical same inputs scratch
      chunk (allowAllocation := allowAllocation)).resourcePool path) = 0 := by
  rcases chunk with ⟨selector, gates⟩
  cases selector with
  | none => exact unitary_count_zero focus noGate noClassical _ path
  | some index => exact bits_count_zero focus noGate noClassical _ _ _ path

lemma code_count_zero (chunks : List (Chunk encoding n))
    (path : (code (services := services) physical same inputs scratch chunks
      (allowAllocation := allowAllocation)).Path) :
    ResourcePool.count focus ((code (services := services) physical same inputs scratch chunks
      (allowAllocation := allowAllocation)).resourcePool path) = 0 := by
  induction chunks with
  | nil => exact unitary_count_zero focus noGate noClassical _ path
  | cons chunk rest ih =>
      change ((atomCode physical same inputs scratch chunk
        (allowAllocation := allowAllocation)).seq
          (code physical same inputs scratch rest
            (allowAllocation := allowAllocation))).Path at path
      change ResourcePool.count focus
        (((atomCode physical same inputs scratch chunk (allowAllocation := allowAllocation)).seq
          (code physical same inputs scratch rest
            (allowAllocation := allowAllocation))).resourcePool path) = 0
      rw [Circuit.resourcePool_count_seq, atom_count_zero focus noGate noClassical, ih,
        Nat.zero_add]
end
end QuantumAlg.EncodedBit.StoredNative.NonNative
