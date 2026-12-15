/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Execution
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Resources

/-! # Every actual source copy and scratch clear in fixed native chunks -/

namespace QuantumAlg.EncodedBit.StoredNative

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {n : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (inputs : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)

private lemma paid_bit_weight {allowAllocation : Bool} {n : Nat}
    (native : Fin n → UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (inputs : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit) (position : Fin n)
    (path : (StoredBits.bitCode (allowAllocation := allowAllocation) (services := services) native
      inputs scratch position).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((StoredBits.bitCode (allowAllocation := allowAllocation) native inputs scratch
        position).resourcePool path) = 1 := by
  unfold StoredBits.bitCode at path ⊢
  rw [StoredWordInput.classicalWeight_seq]
  have copied : ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((BitWord.instruction (allowAllocation := allowAllocation) (execution := StoredBits.model
        services)
        (StoredBits.readOp inputs scratch position)).resourcePool path.1) = 1 := rfl
  rw [copied]
  cases path.2 with
  | inl child =>
      change 1 + ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        ((Circuit.unitary (ctx := ctx) (operations := BitWord.model)
          (classicalOracles := services) (allowAllocation := allowAllocation)
          (native position)).resourcePool child) = 1
      rw [StoredWordInput.pure_classical_weight]
  | inr child =>
      change 1 + ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        ((Circuit.unitary (ctx := ctx) (operations := BitWord.model)
          (classicalOracles := services) (allowAllocation := allowAllocation)
          (UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout)).resourcePool
          child) = 1
      rw [StoredWordInput.pure_classical_weight]

private lemma paid_load_weight {allowAllocation : Bool} {n : Nat}
    (native : Fin n → UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (inputs : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)
    (positions : List (Fin n))
    (path : (StoredBits.loadCode (allowAllocation := allowAllocation) (services := services)
      native inputs scratch positions).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((StoredBits.loadCode (allowAllocation := allowAllocation) native inputs scratch
        positions).resourcePool path) =
        positions.length := by
  induction positions with
  | nil => exact StoredWordInput.pure_classical_weight _ path
  | cons position rest ih =>
      change ((StoredBits.bitCode (allowAllocation := allowAllocation) native inputs scratch
        position).seq
        (StoredBits.loadCode (allowAllocation := allowAllocation) native inputs scratch
          rest)).Path at path
      change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (((StoredBits.bitCode (allowAllocation := allowAllocation) native inputs scratch
          position).seq
          (StoredBits.loadCode (allowAllocation := allowAllocation) native inputs scratch
            rest)).resourcePool path) = _
      rw [StoredWordInput.classicalWeight_seq, paid_bit_weight, ih, List.length_cons]
      omega

/-- All optional slots pay their actual copies and both actual scratch clears. -/
lemma paid_code_weight {allowAllocation : Bool} {n : Nat}
    (native : Fin n → UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (inputs : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)
    (path : (StoredBits.code (allowAllocation := allowAllocation) (services := services) native
      inputs scratch).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((StoredBits.code (allowAllocation := allowAllocation) native inputs scratch).resourcePool
        path) = n + 2 := by
  unfold StoredBits.code at path ⊢
  rw [StoredWordInput.classicalWeight_seq, StoredWordInput.classicalWeight_seq,
    paid_load_weight, List.length_finRange]
  change 1 + (n + 1) = n + 2
  omega

/-- Each actual optional slot pays one copy and two clears on every path. -/
lemma atom_classical_weight {allowAllocation : Bool} (chunk : Chunk encoding n)
    (path : (atomCode (allowAllocation := allowAllocation) (services := services) physical
      sameWires inputs scratch chunk).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((atomCode (allowAllocation := allowAllocation) physical sameWires inputs scratch
        chunk).resourcePool path) =
        if chunk.selector.isSome then 3 else 0 := by
  cases chunk with
  | mk selector gates =>
      cases selector with
      | none => exact StoredWordInput.pure_classical_weight _ path
      | some index => exact paid_code_weight _ _ _ path

/-- The full fixed program pays every optional slot, including identity native arms. -/
lemma code_classical_weight {allowAllocation : Bool} (chunks : List (Chunk encoding n))
    (path : (code (allowAllocation := allowAllocation) (services := services) physical sameWires
      inputs scratch chunks).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code (allowAllocation := allowAllocation) physical sameWires inputs scratch
        chunks).resourcePool path) =
        3 * optionalCount chunks := by
  induction chunks with
  | nil => exact StoredWordInput.pure_classical_weight _ path
  | cons chunk rest ih =>
      change ((atomCode (allowAllocation := allowAllocation) physical sameWires inputs scratch
        chunk).seq
        (code (allowAllocation := allowAllocation) physical sameWires inputs scratch rest)).Path
          at path
      change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (((atomCode (allowAllocation := allowAllocation) physical sameWires inputs scratch
          chunk).seq
          (code (allowAllocation := allowAllocation) physical sameWires inputs scratch
            rest)).resourcePool path) = _
      rw [StoredWordInput.classicalWeight_seq, atom_classical_weight, ih]
      cases selector : chunk.selector with
      | none => simp [optionalCount, selector]
      | some _index =>
          simp [optionalCount, selector]
          omega

end

end QuantumAlg.EncodedBit.StoredNative
