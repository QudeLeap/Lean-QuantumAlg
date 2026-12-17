/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Carry.Placement
import all QuantumAlg.Primitives.MAU.Addition.HRS.OneDirty.Gates

/-!
# Fixed source-port syntax for the original complete recursive HRS adder

Every bridge, low child, high child and join is the original physical
native transformation. Source slots remain genuine supplied classical
bits. The constructor takes widths and fixed ports, and never a value,
Store, inverse witness or mathematical constant.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldPorts

noncomputable section

open Execution EncodedBit GateSpec BinaryLabelEncoding MAU.Addition.HRS

variable {sourceCount : Nat}

/-- The original low child consumes the same low numeric source positions. -/
def lowPorts (width : Nat) (ports : Fin width → Port sourceCount)
    (index : Fin (lowWidth width)) : Port sourceCount :=
  ports ⟨index.val, by have := hrsSplit_width_sum width; have := index.isLt; omega⟩

/-- The original high child consumes the following genuine numeric source positions. -/
def highPorts (width : Nat) (ports : Fin width → Port sourceCount)
    (index : Fin (highWidth width)) : Port sourceCount :=
  ports ⟨lowWidth width + index.val,
    by have := hrsSplit_width_sum width; have := index.isLt; omega⟩

/-- The original width-zero/one branch has one static optional X slot per actual word bit. -/
def baseChunks (width : Nat) (ports : Fin width → Port sourceCount) :
    List (StoredNative.Chunk (oneDirtyEncoding width) sourceCount) :=
  remap ports (List.ofFn fun index : Fin width =>
    (⟨some index, [.x (oneDirtyWordBit width index)]⟩ :
      StoredNative.Chunk (oneDirtyEncoding width) width))

/-- Cast only the public bridge width equality, retaining every original carry source slot. -/
def alignedCarryChunks (low high extra : Nat) (same : (low - 2) + extra = high)
    (ports : Fin low → Port sourceCount) :
    List (StoredNative.Chunk (bridgeEncoding low high) sourceCount) :=
  same ▸ placedCarryChunks low extra ports

/-- The literal original I, J, carry, I, carry, J chronology, including both complete carries. -/
def bridgeChunks (width : Nat) (ports : Fin (lowWidth width) → Port sourceCount) :
    List (StoredNative.Chunk (bridgeEncoding (lowWidth width) (highWidth width)) sourceCount) :=
  let increment := alignedIncrementGates (lowWidth width) (highWidth width)
    (lowWidth width - highWidth width) (increment_capacity width)
  let complement := controlledComplementGates (lowWidth width) (highWidth width)
  let carry := alignedCarryChunks (lowWidth width) (highWidth width)
    (highWidth width - (lowWidth width - 2)) (carry_capacity width) ports
  [⟨none, increment⟩] ++ [⟨none, complement⟩] ++ carry ++
    [⟨none, increment⟩] ++ carry ++ [⟨none, complement⟩]

/-- Complete original recursive native syntax, fixed independently of the stored constant. -/
def oneDirtyChunks (width : Nat) (ports : Fin width → Port sourceCount) :
    List (StoredNative.Chunk (oneDirtyEncoding width) sourceCount) :=
  if _base : width ≤ 1 then baseChunks width ports
  else transform (joinGates width)
    ((bridgeChunks width (lowPorts width ports) ++
      transform (lowChildGates (lowWidth width) (highWidth width))
        (oneDirtyChunks (lowWidth width) (lowPorts width ports))) ++
      transform (highChildGates (lowWidth width) (highWidth width))
        (oneDirtyChunks (highWidth width) (highPorts width ports)))
termination_by width
decreasing_by
  all_goals
    have supported : 2 ≤ width := by omega
    first
    | exact (hrsSplit_decreases width supported).1
    | exact (hrsSplit_decreases width supported).2

private lemma filtered_map_flatMap {Source Target : Type} (items : List Source)
    (selected : Source → Bool) (value : Source → Target) :
    (items.filter selected).map value =
      items.flatMap (fun item => if selected item then [value item] else []) := by
  induction items with
  | nil => rfl
  | cons head rest ih => cases current : selected head <;> simp [current, ih]

private lemma mapTwo_append {A B C : Type} (firstMap : A → B) (secondMap : B → C)
    (first second : List A) :
    ((first ++ second).map firstMap).map secondMap =
      (first.map firstMap).map secondMap ++ (second.map firstMap).map secondMap := by
  rw [List.map_append, List.map_append]

lemma base_word (width : Nat) (ports : Fin width → Port sourceCount)
    {ctx : RuntimeCtx .quantum} (inputs : Fin sourceCount → CInputRef ctx .bit)
    (store : Store ctx) (constant : Fin (2 ^ width))
    (consistent : ∀ bit, portValue inputs store (ports bit) = constant.val.testBit bit.val) :
    StoredNative.word inputs (baseChunks width ports) store =
      oneDirtyBaseGates width constant := by
  rw [baseChunks, remap_word]
  change _ = (Word.constantOneIndices constant).map
    (fun bit => GateSpec.x (oneDirtyWordBit width bit))
  rw [Word.constantOneIndices, filtered_map_flatMap]
  simp only [interpretedWord, List.flatMap_def, List.map_ofFn, Function.comp_def]
  simp_rw [consistent]

lemma alignedCarry_word (low high extra : Nat) (same : (low - 2) + extra = high)
    (ports : Fin low → Port sourceCount) {ctx : RuntimeCtx .quantum}
    (inputs : Fin sourceCount → CInputRef ctx .bit) (store : Store ctx)
    (constant : Fin (2 ^ low))
    (consistent : ∀ bit, portValue inputs store (ports bit) = constant.val.testBit bit.val) :
    StoredNative.word inputs (alignedCarryChunks low high extra same ports) store =
      alignedCarryGates low high extra same constant := by
  subst high
  exact placedCarry_word low extra ports inputs store constant consistent

lemma bridge_word (width : Nat) (ports : Fin (lowWidth width) → Port sourceCount)
    {ctx : RuntimeCtx .quantum} (inputs : Fin sourceCount → CInputRef ctx .bit)
    (store : Store ctx) (constant : Fin (2 ^ lowWidth width))
    (consistent : ∀ bit, portValue inputs store (ports bit) = constant.val.testBit bit.val) :
    StoredNative.word inputs (bridgeChunks width ports) store =
      recursiveBridgeGates width constant := by
  unfold bridgeChunks
  simp only [StoredNative.word_append]
  simp_rw [alignedCarry_word _ _ _ _ ports inputs store constant consistent]
  simp only [StoredNative.word, List.flatMap_cons, List.flatMap_nil,
    StoredNative.selected, List.append_nil]
  rfl

private lemma low_consistent (width : Nat) (ports : Fin width → Port sourceCount)
    {ctx : RuntimeCtx .quantum} (inputs : Fin sourceCount → CInputRef ctx .bit)
    (store : Store ctx) (constant : Fin (2 ^ width))
    (consistent : ∀ bit, portValue inputs store (ports bit) = constant.val.testBit bit.val)
    (index : Fin (lowWidth width)) :
    portValue inputs store (lowPorts width ports index) =
      ((splitWord width) constant).1.val.testBit index.val := by
  rw [lowPorts, consistent, hrsSplit_low_value, Nat.testBit_mod_two_pow]
  simp only [index.isLt, decide_true, Bool.true_and]

private lemma high_consistent (width : Nat) (ports : Fin width → Port sourceCount)
    {ctx : RuntimeCtx .quantum} (inputs : Fin sourceCount → CInputRef ctx .bit)
    (store : Store ctx) (constant : Fin (2 ^ width))
    (consistent : ∀ bit, portValue inputs store (ports bit) = constant.val.testBit bit.val)
    (index : Fin (highWidth width)) :
    portValue inputs store (highPorts width ports index) =
      ((splitWord width) constant).2.val.testBit index.val := by
  rw [highPorts, consistent, hrsSplit_high_value, Nat.testBit_div_two_pow]
  rw [Nat.add_comm index.val]

/-- Every actual source valuation yields the literal original full recursive HRS word. -/
lemma oneDirty_word (width : Nat) (ports : Fin width → Port sourceCount)
    {ctx : RuntimeCtx .quantum} (inputs : Fin sourceCount → CInputRef ctx .bit)
    (store : Store ctx) (constant : Fin (2 ^ width))
    (consistent : ∀ bit, portValue inputs store (ports bit) = constant.val.testBit bit.val) :
    StoredNative.word inputs (oneDirtyChunks width ports) store = oneDirtyGates width constant := by
  induction width using Nat.strong_induction_on with
  | ind width ih =>
      by_cases base : width ≤ 1
      · rw [oneDirtyChunks, dite_eq_left base, oneDirtyGates, dite_eq_left base]
        exact base_word width ports inputs store constant consistent
      · rw [oneDirtyChunks, dite_eq_right base, oneDirtyGates, dite_eq_right base]
        rw [word_transform _ rfl (by intro first second; simp only [joinGates, List.map_append])]
        rw [StoredNative.word_append, StoredNative.word_append]
        rw [word_transform _ rfl (by
          intro first second; simp only [lowChildGates, List.map_append])]
        rw [word_transform _ rfl (by
          intro first second; exact mapTwo_append _ _ first second)]
        have decrease := hrsSplit_decreases width (by omega)
        rw [ih (lowWidth width) decrease.1 (lowPorts width ports)
          ((splitWord width) constant).1 (low_consistent width ports inputs store constant
            consistent)]
        rw [ih (highWidth width) decrease.2 (highPorts width ports)
          ((splitWord width) constant).2 (high_consistent width ports inputs store constant
            consistent)]
        rw [bridge_word width (lowPorts width ports) inputs store
          ((splitWord width) constant).1 (low_consistent width ports inputs store constant
            consistent)]
        rfl

end

end Inversion.Runtime.FoldPorts

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
