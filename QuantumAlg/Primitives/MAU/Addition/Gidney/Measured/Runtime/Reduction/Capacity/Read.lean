/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Bits
import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Core.Execution.Store.Read

/-!
# Actual extended-modulus reads for every public word capacity

The high arithmetic bit distinguishes the full-capacity modulus from an
exactly representable low word. The latter is copied by one real word-resize
operation. Width zero and width one retain their original positive-modulus
domains; no parity, primality or positive-width input condition is added.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity

noncomputable section

open Execution

variable {width : Nat} {ctx : RuntimeCtx .quantum}

/-- The actual boundary bit in the original extended modulus cell. -/
def highInput (modulus : CInputRef ctx (.unsignedWord (width + 1))) : CInputRef ctx .bit :=
  bitInput modulus ⟨width, Nat.lt_succ_self width⟩

/-- Copy the original extended modulus to one supplied real low-word output cell. -/
def copyLowOp (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord width) ctx ctx :=
  .wordResize (width + 1) width ctx modulus output

/-- The interpreted BitVec has exactly the natural value of its actual nominal Store read. -/
lemma capacity_storedWord_toNat (source : CInputRef ctx (.unsignedWord width))
    (store : Store ctx) : (storedWord source store).toNat = (store.read source).toNat := by
  cases actual : store.read source with
  | unsignedWord value => simp only [storedWord, actual]; rfl

/-- Under the original capacity bound, the high bit is true exactly at the dyadic boundary. -/
lemma capacity_high_bit (value : BitVec (width + 1)) (fitted : value.toNat ≤ 2 ^ width) :
    value.getLsbD width = decide (value.toNat = 2 ^ width) := by
  change value.toNat.testBit width = _
  by_cases full : value.toNat = 2 ^ width
  · simp only [full, Nat.testBit_two_pow, decide_true]
  · have below : value.toNat < 2 ^ width := by omega
    rw [Nat.testBit_lt_two_pow below, decide_eq_false full]

/-- The fixed branch observes that boundary through the actual structural input reference. -/
lemma capacity_high_read (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (store : Store ctx) (fitted : (storedWord modulus store).toNat ≤ 2 ^ width) :
    (store.read (highInput modulus)).toBool =
      decide ((storedWord modulus store).toNat = 2 ^ width) := by
  rw [highInput, bitInput_read]
  exact capacity_high_bit _ fitted

/-- The actual false arm represents the complete modulus in the original low-word capacity. -/
lemma capacity_high_false (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (store : Store ctx) (fitted : (storedWord modulus store).toNat ≤ 2 ^ width)
    (selected : (store.read (highInput modulus)).toBool = false) :
    (storedWord modulus store).toNat < 2 ^ width := by
  rw [capacity_high_read modulus store fitted] at selected
  have different := of_decide_eq_false selected
  omega

/-- The actual true arm retains the full modulus rather than truncating it to zero. -/
lemma capacity_high_true (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (store : Store ctx) (fitted : (storedWord modulus store).toNat ≤ 2 ^ width)
    (selected : (store.read (highInput modulus)).toBool = true) :
    (storedWord modulus store).toNat = 2 ^ width := by
  rw [capacity_high_read modulus store fitted] at selected
  exact of_decide_eq_true selected

/-- The paid low-word operation writes exactly its declared resize of the original real read. -/
lemma capacity_copyLow_output (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) :
    (store.applyOp (copyLowOp modulus output)).read (.storage output.toCStorageRef) =
      CShape.wordResize width (store.read modulus) :=
  Store.read_applyOp_output store (copyLowOp modulus output)

/-- The real paid output is exactly the low word of the original complete modulus read. -/
lemma capacity_copyLow_word (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) :
    storedWord (.storage output.toCStorageRef) (store.applyOp (copyLowOp modulus output)) =
      BitVec.ofNat width (storedWord modulus store).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [capacity_storedWord_toNat, capacity_copyLow_output, capacity_storedWord_toNat]
  rfl

/-- The actual false-arm capacity proof makes this paid resize lossless. -/
lemma capacity_copyLow_exact (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx)
    (fitted : (storedWord modulus store).toNat < 2 ^ width) :
    (storedWord (.storage output.toCStorageRef)
      (store.applyOp (copyLowOp modulus output))).toNat = (storedWord modulus store).toNat := by
  rw [capacity_storedWord_toNat, capacity_copyLow_output]
  rw [capacity_storedWord_toNat] at fitted ⊢
  change (store.read modulus).toNat % (2 ^ width) = (store.read modulus).toNat
  exact Nat.mod_eq_of_lt fitted

/-- Every structurally separate original input keeps its complete actual nominal value. -/
lemma capacity_copyLow_read (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx)
    {shape : CShape} (observed : CInputRef ctx shape)
    (separate : output.key ∉ observed.storageKeys) :
    (store.applyOp (copyLowOp modulus output)).read observed = store.read observed :=
  Store.read_applyOp_of_not_mem_storageKeys store (copyLowOp modulus output) observed separate

/-- Positive modulus at width zero is exactly one; its actual program can be literal identity. -/
lemma capacity_width_zero_domain (modulus : Nat)
    (positive : 0 < modulus) (fitted : modulus ≤ 2 ^ 0) : modulus = 1 := by
  norm_num at fitted
  omega

/-- The non-full positive modulus at width one is also exactly one. -/
lemma capacity_width_one_nonfull (modulus : Nat)
    (positive : 0 < modulus) (fitted : modulus < 2 ^ 1) : modulus = 1 := by
  norm_num at fitted
  omega

/-- The original canonical input and offset are both zero for modulus one. -/
lemma capacity_modulus_one_values (constant input : Nat)
    (constantBound : constant < 1) (inputBound : input < 1) : constant = 0 ∧ input = 0 := by
  omega

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity
