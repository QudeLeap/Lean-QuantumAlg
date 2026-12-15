/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed
import all QuantumAlg.Components.Classical.Modular.NativePower.LayoutLaws
import all QuantumAlg.Core.Execution.Store.Read

/-! # Initialization and storage separation for the borrowed-modulus power loop -/

namespace QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime.Borrowed

open Execution

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

def enterPower (store : Store ctx) (width : Nat) : Store (powerCtx ctx width) :=
  (store.pushWorkspace ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh).pushWorkspace (baseCtx ctx width).canonicalFreshKey
    (.unsignedWord width) (baseCtx ctx width).canonicalFreshKey_fresh

def leavePower (store : Store (powerCtx ctx width)) : Store ctx :=
  Store.popWorkspace ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh
    (Store.popWorkspace (baseCtx ctx width).canonicalFreshKey (.unsignedWord width)
      (baseCtx ctx width).canonicalFreshKey_fresh store)

lemma enterPower_read {shape : CShape} (store : Store ctx)
    (input : CInputRef ctx shape) (width : Nat) :
    (enterPower store width).read (underPower input width) = store.read input := by
  simp only [enterPower, underPower, Store.read_pushWorkspace_underWorkspace]

lemma leavePower_read {shape : CShape} (store : Store (powerCtx ctx width))
    (input : CInputRef ctx shape) :
    (leavePower store).read input = store.read (underPower input width) := by
  simp only [leavePower, underPower, Store.read_popWorkspace_underWorkspace]

private lemma scope_keys (ctx : RuntimeCtx kind) (width : Nat) :
    (powerCtx ctx width).keys = [(accumulatorCell ctx width).key, (baseCell ctx width).key]
      ++ ctx.keys := rfl

lemma accumulator_ne_base (ctx : RuntimeCtx kind) (width : Nat) :
    (accumulatorCell ctx width).key ≠ (baseCell ctx width).key := by
  have unique := (powerCtx ctx width).keysNodup
  change (powerCtx ctx width).keys.Nodup at unique
  rw [scope_keys] at unique
  exact fun same => (List.nodup_cons.mp unique).1 (List.mem_cons.mpr (Or.inl same))

lemma input_separation {shape : CShape} (input : CInputRef ctx shape) (width : Nat) :
    (baseCell ctx width).key ∉ (underPower input width).storageKeys ∧
    (accumulatorCell ctx width).key ∉ (underPower input width).storageKeys := by
  have unique := (powerCtx ctx width).keysNodup
  change (powerCtx ctx width).keys.Nodup at unique
  rw [scope_keys] at unique
  simp only [underPower, CInputRef.storageKeys_underWorkspace]
  have separate := (List.nodup_append.mp unique).2.2
  have absent (key : StorageKey)
      (internal : key ∈ [(accumulatorCell ctx width).key, (baseCell ctx width).key]) :
      key ∉ input.storageKeys :=
    fun present => separate key internal key (input.storageKeys_subset_context present) rfl
  exact ⟨absent _ (by simp), absent _ (by simp)⟩

lemma writeUnderPower_read {shape : CShape} (output : CWriteRef ctx shape) (width : Nat) :
    wordRead (writeUnderPower output width) = underPower (wordRead output) width := rfl

/-! The actual setup writes only the fresh base and accumulator heads. -/

def initializedStore (base : CInputRef ctx (.canonicalResidue width))
    (store : Store (powerCtx ctx width)) : Store (powerCtx ctx width) :=
  (store.applyOp (unpackBaseOp base)).applyOp (initializeOp ctx width)

lemma initialized_read_original (base : CInputRef ctx (.canonicalResidue width))
    (store : Store ctx) {shape : CShape} (input : CInputRef ctx shape) :
    (initializedStore base (enterPower store width)).read (underPower input width) =
      store.read input := by
  have separate := input_separation input width
  unfold initializedStore
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (initializeOp ctx width) _ separate.2,
    Store.read_applyOp_of_not_mem_storageKeys _ (unpackBaseOp base) _ separate.1,
    enterPower_read]

lemma initialized_base (base : CInputRef ctx (.canonicalResidue width)) (store : Store ctx) :
    (initializedStore base (enterPower store width)).read (wordRead (baseCell ctx width)) =
      CShape.unpackCanonicalResidue width (store.read base) := by
  unfold initializedStore
  have separate : (accumulatorCell ctx width).key ∉
      (wordRead (baseCell ctx width)).storageKeys :=
    fun present => accumulator_ne_base ctx width (List.mem_singleton.mp present)
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (initializeOp ctx width)
    (wordRead (baseCell ctx width)) separate]
  change ((enterPower store width).applyOp (unpackBaseOp base)).read
    (.storage (unpackBaseOp base).outputRef.toCStorageRef) = _
  rw [Store.read_applyOp_output]
  change CShape.unpackCanonicalResidue width
    ((enterPower store width).read (underPower base width)) = _
  rw [enterPower_read]

lemma initialized_accumulator (base : CInputRef ctx (.canonicalResidue width))
    (store : Store ctx) :
    (initializedStore base (enterPower store width)).read (wordRead (accumulatorCell ctx width)) =
      CShape.wordOfNat width 1 := by
  have zero :
      ((enterPower store width).applyOp (unpackBaseOp base)).read
        (wordRead (accumulatorCell ctx width)) = CShape.wordOfNat width 0 := by
    have separate : (baseCell ctx width).key ∉
        (wordRead (accumulatorCell ctx width)).storageKeys :=
      fun present => (accumulator_ne_base ctx width).symm (List.mem_singleton.mp present)
    exact (Store.read_applyOp_of_not_mem_storageKeys _ (unpackBaseOp base)
      (wordRead (accumulatorCell ctx width)) separate).trans rfl
  change (((enterPower store width).applyOp (unpackBaseOp base)).applyOp
    (initializeOp ctx width)).read (.storage (initializeOp ctx width).outputRef.toCStorageRef) = _
  rw [Store.read_applyOp_output]
  change CShape.wordOfNat width
    ((((enterPower store width).applyOp (unpackBaseOp base)).read
      (wordRead (accumulatorCell ctx width))).toNat + 1) = _
  rw [zero]
  simp only [CShape.wordOfNat_val, Nat.zero_mod, Nat.zero_add]

end QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime.Borrowed
