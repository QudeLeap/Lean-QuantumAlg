/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Construction
import all QuantumAlg.Components.Classical.Modular.NativePower.LayoutLaws
import all QuantumAlg.Core.Execution.Store.Read

/-!
# Paid preparation of runtime modular-power inputs

All original reads survive the actual unpack, modulus copy and increment.
The fresh accumulator starts at zero. The copied modulus is exactly the
caller's word; no mathematical specification occurs in these operations.
-/

namespace QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime

open Execution

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- Actual store after unpacking the original base and copying the original extended modulus. -/
def loadedStore (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width)) (store : Store (powerCtx ctx width)) :
    Store (powerCtx ctx width) :=
  (store.applyOp (unpackBaseOp base)).applyOp (copyModulusOp modulus)

/-- The genuine accumulator increment follows the two actual input operations. -/
def initializedStore (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width)) (store : Store (powerCtx ctx width)) :
    Store (powerCtx ctx width) :=
  (loadedStore modulus base store).applyOp (initializeOp ctx width)

private lemma keyFree {written observed : CShape} (write : CWriteRef ctx written)
    (read : CWriteRef ctx observed) (different : write.key ≠ read.key) :
    write.key ∉ (wordRead read).storageKeys :=
  fun present => different (List.mem_singleton.mp present)

/-- Every original input retains its original value through the three real setup operations. -/
lemma initialized_read_original (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width)) (store : Store ctx)
    {shape : CShape} (other : CInputRef ctx shape) :
    (initializedStore modulus base (enterPower store width)).read (underPower other width) =
      store.read other := by
  have separated := nativePower_input_separation other width
  unfold initializedStore loadedStore
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (initializeOp ctx width)
    (underPower other width) separated.2.2]
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (copyModulusOp modulus)
    (underPower other width) separated.1]
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (unpackBaseOp base)
    (underPower other width) separated.2.1]
  exact nativePower_enterPower_read store other width

/-- The actual raw base is the unpacking of the caller's same original nominal residue. -/
lemma initialized_base (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width)) (store : Store ctx) :
    (initializedStore modulus base (enterPower store width)).read
      (wordRead (baseCell ctx width)) = CShape.unpackCanonicalResidue width (store.read base) := by
  have separated := nativePower_scope_separation ctx width
  unfold initializedStore loadedStore
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (initializeOp ctx width)
    (wordRead (baseCell ctx width))
    (keyFree (accumulatorCell ctx width) (baseCell ctx width) separated.2.2)]
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (copyModulusOp modulus)
    (wordRead (baseCell ctx width))
    (keyFree (modulusCell ctx width) (baseCell ctx width) separated.1)]
  change ((enterPower store width).applyOp (unpackBaseOp base)).read
    (.storage (unpackBaseOp base).outputRef.toCStorageRef) = _
  rw [Store.read_applyOp_output]
  change CShape.unpackCanonicalResidue width
    ((enterPower store width).read (underPower base width)) = _
  rw [nativePower_enterPower_read]

/-- The copied extended word is the caller's full modulus, with no truncation or literal loader. -/
lemma initialized_modulus (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width)) (store : Store ctx) :
    (initializedStore modulus base (enterPower store width)).read
      (wordRead (modulusCell ctx width)) = store.read modulus := by
  have separated := nativePower_scope_separation ctx width
  unfold initializedStore loadedStore
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (initializeOp ctx width)
    (wordRead (modulusCell ctx width))
    (keyFree (accumulatorCell ctx width) (modulusCell ctx width) separated.2.1)]
  change (((enterPower store width).applyOp (unpackBaseOp base)).applyOp
    (copyModulusOp modulus)).read (.storage (copyModulusOp modulus).outputRef.toCStorageRef) = _
  rw [Store.read_applyOp_output]
  change ((enterPower store width).applyOp (unpackBaseOp base)).read
    (underPower modulus width) = _
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (unpackBaseOp base)
    (underPower modulus width) (nativePower_input_separation modulus width).2.1]
  exact nativePower_enterPower_read store modulus width

/-- Setup preserves the actual fresh zero accumulator before its own increment. -/
lemma loaded_accumulator (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width)) (store : Store ctx) :
    (loadedStore modulus base (enterPower store width)).read
      (wordRead (accumulatorCell ctx width)) = CShape.wordOfNat width 0 := by
  have separated := nativePower_scope_separation ctx width
  unfold loadedStore
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (copyModulusOp modulus)
    (wordRead (accumulatorCell ctx width))
    (keyFree (modulusCell ctx width) (accumulatorCell ctx width) (Ne.symm separated.2.1))]
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (unpackBaseOp base)
    (wordRead (accumulatorCell ctx width))
    (keyFree (baseCell ctx width) (accumulatorCell ctx width) (Ne.symm separated.2.2))]
  exact nativePower_enterPower_accumulator store width

/-- The actual increment initializes one in the declared finite accumulator width. -/
lemma initialized_accumulator (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width)) (store : Store ctx) :
    (initializedStore modulus base (enterPower store width)).read
      (wordRead (accumulatorCell ctx width)) = CShape.wordOfNat width 1 := by
  change ((loadedStore modulus base (enterPower store width)).applyOp (initializeOp ctx width)).read
    (.storage (initializeOp ctx width).outputRef.toCStorageRef) = _
  rw [Store.read_applyOp_output]
  change CShape.wordOfNat width
    (((loadedStore modulus base (enterPower store width)).read
      (wordRead (accumulatorCell ctx width))).toNat + 1) = _
  rw [loaded_accumulator]
  simp only [CShape.wordOfNat_val, Nat.zero_mod, Nat.zero_add]

end

end QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime
