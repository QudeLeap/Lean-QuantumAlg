/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Resources

/-! # Actual native gate counts of fixed paid native chunks -/

namespace QuantumAlg.EncodedBit.StoredNative

noncomputable section
open Execution EncodedBit GateSpec

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {allowAllocation : Bool}
  (coordinate : AlgorithmGate.Coordinate)

private lemma count_seq (first second : Circuit (StoredBits.model services) ctx ctx allowAllocation)
    (path : (first.seq second).Path) :
    ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((first.seq second).resourcePool path) =
      ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
        (first.resourcePool path.1) +
        ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
          (second.resourcePool path.2) := by
  simp only [Circuit.resourcePool, Circuit.eventTrace, ResourcePool.ofList_append,
    ResourcePool.count_add]

private lemma bit_count {n : Nat}
    (native : Fin n → UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (inputs : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)
    (bound : Fin n → Nat)
    (nativeBound : ∀ i, ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((native i).eventCost BitWord.model services) ≤ bound i)
    (i : Fin n)
    (path : (StoredBits.bitCode (allowAllocation := allowAllocation) (services := services)
      native inputs scratch i).Path) :
    ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((StoredBits.bitCode (allowAllocation := allowAllocation) native inputs scratch
        i).resourcePool
        path) ≤ bound i := by
  unfold StoredBits.bitCode at path ⊢
  rw [count_seq]
  have copied : ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((BitWord.instruction (execution := StoredBits.model services)
        (allowAllocation := allowAllocation) (StoredBits.readOp inputs scratch i)).resourcePool
          path.1) = 0 := rfl
  rw [copied, Nat.zero_add]
  cases path.2 with
  | inl selected =>
      change ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
        (ResourcePool.ofList ((native i).eventTrace BitWord.model services)) ≤ bound i
      rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost (native i) BitWord.model services]
      exact nativeBound i
  | inr selected => exact Nat.zero_le _

private lemma load_count {n : Nat}
    (native : Fin n → UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (inputs : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)
    (bound : Fin n → Nat)
    (nativeBound : ∀ i, ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((native i).eventCost BitWord.model services) ≤ bound i)
    (positions : List (Fin n))
    (path : (StoredBits.loadCode (allowAllocation := allowAllocation) (services := services)
      native inputs scratch positions).Path) :
    ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((StoredBits.loadCode (allowAllocation := allowAllocation) native inputs scratch
        positions).resourcePool
        path) ≤ (positions.map bound).sum := by
  induction positions with
  | nil => exact Nat.zero_le _
  | cons i rest ih =>
      change ((StoredBits.bitCode (allowAllocation := allowAllocation) native inputs scratch i).seq
        (StoredBits.loadCode (allowAllocation := allowAllocation) native inputs scratch rest)).Path
          at path
      change ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
        (((StoredBits.bitCode (allowAllocation := allowAllocation) native inputs scratch i).seq
          (StoredBits.loadCode (allowAllocation := allowAllocation) native inputs scratch
            rest)).resourcePool
            path) ≤ _
      rw [count_seq]
      exact Nat.add_le_add (bit_count coordinate native inputs scratch bound nativeBound i path.1)
        (ih path.2)

private lemma bits_count {n : Nat}
    (native : Fin n → UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (inputs : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)
    (bound : Fin n → Nat)
    (nativeBound : ∀ i, ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((native i).eventCost BitWord.model services) ≤ bound i)
    (path : (StoredBits.code (allowAllocation := allowAllocation) (services := services)
      native inputs scratch).Path) :
    ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((StoredBits.code (allowAllocation := allowAllocation) native inputs scratch).resourcePool
        path) ≤ ((List.finRange n).map bound).sum := by
  unfold StoredBits.code at path ⊢
  rw [count_seq, count_seq]
  have clear_zero (p : (BitWord.instruction (execution := StoredBits.model services)
      (allowAllocation := allowAllocation) (StoredBits.clearOp scratch)).Path) :
      ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
        ((BitWord.instruction (execution := StoredBits.model services)
          (allowAllocation := allowAllocation) (StoredBits.clearOp scratch)).resourcePool p) = 0 :=
    rfl
  rw [clear_zero, clear_zero, Nat.add_zero, Nat.zero_add]
  exact load_count coordinate native inputs scratch bound nativeBound _ path.2.1

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {n : Nat}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (inputs : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)

private lemma native_count (gates : List (GateSpec encoding)) :
    ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((StoredWordInput.nativeAt physical sameWires gates).eventCost BitWord.model services) ≤
        gates.length := by
  rw [UnitaryCircuit.unitaryCircuit_event_count_classical_context]
  change ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
    (programList physical .empty gates).eventCost ≤ gates.length
  exact (Multiset.count_le_card _ _).trans_eq (programList_eventCost_card _ _ _)

private lemma atom_count (chunk : StoredNative.Chunk encoding n)
    (path : (StoredNative.atomCode (allowAllocation := allowAllocation) (services := services)
      physical sameWires inputs scratch chunk).Path) :
    ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((StoredNative.atomCode (allowAllocation := allowAllocation) physical sameWires inputs scratch
        chunk).resourcePool path) ≤ chunk.gates.length := by
  cases chunk with
  | mk selector gates =>
      cases selector with
      | none =>
          change ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
            (ResourcePool.ofList ((StoredWordInput.nativeAt physical sameWires gates).eventTrace
              BitWord.model services)) ≤ gates.length
          rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost
            (StoredWordInput.nativeAt physical sameWires gates) BitWord.model services]
          exact native_count coordinate physical sameWires gates
      | some i =>
          have actual := bits_count coordinate
            (fun _ : Fin 1 => StoredWordInput.nativeAt physical sameWires gates)
            (fun _ => inputs i) scratch (fun _ => gates.length)
            (fun _ => native_count coordinate physical sameWires gates) path
          simpa only [StoredNative.atomCode, StoredNative.optionalCode, List.finRange_succ,
            List.finRange_zero, List.map_nil, List.map_cons, List.sum_cons, List.sum_nil,
            List.map_map, List.map_nil, Nat.add_zero] using actual

/-- Each actual native coordinate is bounded by all statically stored native gate slots. -/
lemma code_gate_count_le_staticNativeSlots (chunks : List (StoredNative.Chunk encoding n))
    (path : (StoredNative.code (allowAllocation := allowAllocation) (services := services)
      physical sameWires inputs scratch chunks).Path) :
    ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
      ((StoredNative.code (allowAllocation := allowAllocation) physical sameWires inputs scratch
        chunks).resourcePool path) ≤ StoredNative.staticNativeSlots chunks := by
  induction chunks with
  | nil => exact Nat.zero_le _
  | cons chunk rest ih =>
      change ((StoredNative.atomCode (allowAllocation := allowAllocation) physical sameWires inputs
        scratch chunk).seq (StoredNative.code (allowAllocation := allowAllocation) physical
          sameWires inputs scratch rest)).Path at path
      change ResourcePool.count (model := StoredBits.model services) (.gate coordinate)
        (((StoredNative.atomCode (allowAllocation := allowAllocation) physical sameWires inputs
          scratch chunk).seq (StoredNative.code (allowAllocation := allowAllocation) physical
            sameWires inputs scratch rest)).resourcePool path) ≤ _
      rw [count_seq]
      exact Nat.add_le_add (atom_count coordinate physical sameWires inputs scratch chunk path.1)
        (ih path.2)

end
end QuantumAlg.EncodedBit.StoredNative
