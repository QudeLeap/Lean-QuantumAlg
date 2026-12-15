/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Correspondence
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Index.Keys
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Separation

/-! # Wiring the private words of a measured restoration -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Workspace

open Execution ClassicalWorkspace

noncomputable section

def shape (extra : Nat) (_ : Fin (passes extra + 3)) : CShape := .unsignedWord (extra + 3)

def shapes (extra : Nat) : List CShape := List.ofFn (shape extra)

def accumulatorSlot (extra : Nat) : Fin (passes extra + 3) := ⟨0, by omega⟩

def shiftedSlot (extra : Nat) : Fin (passes extra + 3) := ⟨1, by omega⟩

def maskSlot (extra : Nat) : Fin (passes extra + 3) := ⟨2, by omega⟩

variable {extra : Nat} {outer inner : RuntimeCtx .quantum} (cells : Cells inner (shapes extra))

def slot (index : Fin (passes extra + 3)) : CWriteRef inner (.unsignedWord (extra + 3)) :=
  refAt (shape extra) cells index

def address {extra : Nat} (index : Fin (passes extra)) : Fin (passes extra + 3) :=
  ⟨index.val + 3, by omega⟩

def input (index : Fin (passes extra + 3)) : CInputRef inner (.unsignedWord (extra + 3)) :=
  .storage (slot cells index).toCStorageRef

def regs : Registers extra inner :=
  { mask := input cells (maskSlot extra)
    divisor := fun i => input cells (address i)
    accumulator := slot cells (accumulatorSlot extra)
    shifted := slot cells (shiftedSlot extra) }

variable (distinct : cells.Distinct) (lift : Transport outer inner)
  (separate : cells.TransportSeparated lift)

include distinct in
lemma apart {i j : Fin (passes extra + 3)} (ne : i ≠ j) :
    (slot cells i).key ≠ (slot cells j).key :=
  fun same => ne (workspaceCells_refAt_key_injective (shape extra) cells distinct same)

include distinct in
lemma avoids {i j : Fin (passes extra + 3)} (ne : i ≠ j) :
    (slot cells i).key ∉ (input cells j).storageKeys :=
  fun present => apart cells distinct ne (List.mem_singleton.mp present)

include separate in
lemma outside (index : Fin (passes extra + 3)) {s : CShape} (source : CInputRef outer s) :
    (slot cells index).key ∉ (lift.liftInput source).storageKeys :=
  Cells.workspaceCells_transportSeparated_avoids_of_mem cells lift separate
    (workspaceCells_refAt_key_mem_keys (shape extra) cells index) source

include distinct separate in
lemma fresh : (regs cells).Fresh lift where
  mask := ⟨avoids cells distinct (i := accumulatorSlot extra) (j := maskSlot extra)
      (fun h => (by decide : 0 ≠ 2) (congrArg Fin.val h)),
    avoids cells distinct (i := shiftedSlot extra) (j := maskSlot extra)
      (fun h => (by decide : 1 ≠ 2) (congrArg Fin.val h))⟩
  caller := fun source => ⟨outside cells lift separate (accumulatorSlot extra) source,
    outside cells lift separate (shiftedSlot extra) source⟩

include distinct in
lemma ready (store : Store inner)
    (values : ∀ i, (store.read (input cells (address i))).toNat = 2 ^ Registers.distance i) :
    (regs cells).Ready store where
  distinct := apart cells distinct (i := shiftedSlot extra) (j := accumulatorSlot extra)
      (fun h => (by decide : 1 ≠ 0) (congrArg Fin.val h))
  outside := fun i =>
    ⟨avoids cells distinct (i := accumulatorSlot extra) (j := address i) (by
        intro h
        have eq := congrArg Fin.val h
        simp [address, accumulatorSlot] at eq),
      avoids cells distinct (i := shiftedSlot extra) (j := address i) (by
        intro h
        have eq := congrArg Fin.val h
        simp [address, shiftedSlot] at eq)⟩
  divisorValue := values

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Workspace
