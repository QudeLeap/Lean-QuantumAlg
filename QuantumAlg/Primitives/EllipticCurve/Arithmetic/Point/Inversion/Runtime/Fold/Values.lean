/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Record

/-!
# Actual common-word values after all five paid forward Fold phases

Each intermediate Store is returned by the preceding real record. The final
values follow from the original four paid preparation operations, rather than
from supplied constant labels. Quantum labels and histories are not restricted.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldCode

noncomputable section

open Execution EncodedBit ClassicalRoutines.CounterDispatch

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (scratch : CWriteRef ctx .bit)

private lemma native_slot_value (backwards : Bool)
    (source : CInputRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) (observed : CWriteRef ctx (.unsignedWord ((w + 1) + 3)))
    (different : scratch.key ≠ observed.key) :
    ((nativeRecord (services := services) role within sameWires scratch backwards
      source body store).1.read (readWord observed)).toNat =
        (store.read (readWord observed)).toNat :=
  congrArg (fun value : CShape.Value (.unsignedWord ((w + 1) + 3)) => value.toNat)
    (nativeRecord_read (services := services) role within sameWires scratch backwards
      source body store (readWord observed)
      (by simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using different))

private lemma negative_other_slot_value (backwards : Bool)
    (slot observed : CWriteRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) (slotDifferent : slot.key ≠ observed.key)
    (scratchDifferent : scratch.key ≠ observed.key) :
    ((negativeRecord (services := services) role within sameWires scratch backwards
      slot body store).1.read (readWord observed)).toNat =
        (store.read (readWord observed)).toNat :=
  congrArg (fun value : CShape.Value (.unsignedWord ((w + 1) + 3)) => value.toNat)
    (negativeRecord_frame (services := services) role within sameWires scratch backwards
      slot body store (readWord observed)
      (by simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using slotDifferent)
      (by simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using scratchDifferent))

/-- The half cell is restored through all five actual forward records, including reflection. -/
lemma fold_forward_half_value (refs : Constants.Refs ctx (w + 1))
    (separate : Constants.Separate refs) (store : Store ctx)
    (positive : 0 < (store.read (readWord refs.half)).toNat)
    (different : scratch.key ≠ refs.half.key) :
    ((forwardRecord (services := services) role within sameWires refs scratch store).1.read
      (readWord refs.half)).toNat = (store.read (readWord refs.half)).toNat := by
  let a : Store ctx := (negativeRecord (services := services)
    role within sameWires scratch false refs.half (halfBody within) store).1
  let b : Store ctx := (nativeRecord (services := services)
    role within sameWires scratch false (readWord refs.half) (lowBody within) a).1
  let c : Store ctx := (nativeRecord (services := services)
    role within sameWires scratch false (readWord refs.half) flagBody b).1
  let d : Store ctx := (nativeRecord (services := services)
    role within sameWires scratch false (readWord refs.half) flagBody c).1
  have first : (a.read (readWord refs.half)).toNat =
      (store.read (readWord refs.half)).toNat :=
    negativeRecord_restores (services := services) role within sameWires scratch false
      refs.half (halfBody within) store positive different
  have low := native_slot_value (services := services) role within sameWires scratch false
    (readWord refs.half) (lowBody within) a refs.half different
  have flagOne := native_slot_value (services := services) role within sameWires scratch false
    (readWord refs.half) flagBody b refs.half different
  have flagTwo := native_slot_value (services := services) role within sameWires scratch false
    (readWord refs.half) flagBody c refs.half different
  change ((negativeRecord (services := services) role within sameWires scratch false refs.plus
    (reflectionBody within) d).1.read (readWord refs.half)).toNat = _
  exact (negative_other_slot_value (services := services) role within sameWires scratch false
    refs.plus refs.half (reflectionBody within) d separate.plus_ne_half different).trans
      (flagTwo.trans (flagOne.trans (low.trans first)))

/-- The final plus value follows the real Stores before and after the complete reflection. -/
lemma fold_forward_plus_value (refs : Constants.Refs ctx (w + 1))
    (separate : Constants.Separate refs) (store : Store ctx)
    (positive : 0 < (store.read (readWord refs.plus)).toNat)
    (different : scratch.key ≠ refs.plus.key) :
    ((forwardRecord (services := services) role within sameWires refs scratch store).1.read
      (readWord refs.plus)).toNat = (store.read (readWord refs.plus)).toNat := by
  let a : Store ctx := (negativeRecord (services := services)
    role within sameWires scratch false refs.half (halfBody within) store).1
  let b : Store ctx := (nativeRecord (services := services)
    role within sameWires scratch false (readWord refs.half) (lowBody within) a).1
  let c : Store ctx := (nativeRecord (services := services)
    role within sameWires scratch false (readWord refs.half) flagBody b).1
  let d : Store ctx := (nativeRecord (services := services)
    role within sameWires scratch false (readWord refs.half) flagBody c).1
  have first := negative_other_slot_value (services := services) role within sameWires scratch
    false refs.half refs.plus (halfBody within) store (Ne.symm separate.plus_ne_half) different
  have low := native_slot_value (services := services) role within sameWires scratch false
    (readWord refs.half) (lowBody within) a refs.plus different
  have flagOne := native_slot_value (services := services) role within sameWires scratch false
    (readWord refs.half) flagBody b refs.plus different
  have flagTwo := native_slot_value (services := services) role within sameWires scratch false
    (readWord refs.half) flagBody c refs.plus different
  have beforeReflection : (d.read (readWord refs.plus)).toNat =
      (store.read (readWord refs.plus)).toNat :=
    flagTwo.trans (flagOne.trans (low.trans first))
  have positiveBefore : 0 < (d.read (readWord refs.plus)).toNat := by
    rw [beforeReflection]
    exact positive
  change ((negativeRecord (services := services) role within sameWires scratch false refs.plus
    (reflectionBody within) d).1.read (readWord refs.plus)).toNat = _
  exact (negativeRecord_restores (services := services) role within sameWires scratch false
    refs.plus (reflectionBody within) d positiveBefore different).trans beforeReflection

/-- Both final values are delivered by the same actual four-operation preparation and Fold. -/
lemma fold_forward_prepared_values (refs : Constants.Refs ctx (w + 1))
    (separate : Constants.Separate refs) (store : Store ctx)
    (scratchHalf : scratch.key ≠ refs.half.key) (scratchPlus : scratch.key ≠ refs.plus.key) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    let actual := (forwardRecord (services := services)
      role within sameWires refs scratch prepared).1
    (actual.read (readWord refs.plus)).toNat = (store.read refs.input).toNat + 1 ∧
      (actual.read (readWord refs.half)).toNat = (store.read refs.input).toNat / 2 + 1 := by
  let prepared : Store ctx :=
    (Constants.prepareStep (model := StoredBits.model services) refs store false).1
  have values : (prepared.read (readWord refs.plus)).toNat = (store.read refs.input).toNat + 1 ∧
      (prepared.read (readWord refs.half)).toNat = (store.read refs.input).toNat / 2 + 1 :=
    Constants.prepare_values (model := StoredBits.model services) refs separate store false
  have plusPositive : 0 < (prepared.read (readWord refs.plus)).toNat := by
    rw [values.1]
    omega
  have halfPositive : 0 < (prepared.read (readWord refs.half)).toNat := by
    rw [values.2]
    omega
  exact ⟨(fold_forward_plus_value (services := services) role within sameWires scratch
      refs separate prepared plusPositive scratchPlus).trans values.1,
    (fold_forward_half_value (services := services) role within sameWires scratch
      refs separate prepared halfPositive scratchHalf).trans values.2⟩

/-- The actual fresh reverse restores the half cell after reflection, flags, low and half. -/
lemma fold_backward_half_value (refs : Constants.Refs ctx (w + 1))
    (separate : Constants.Separate refs) (store : Store ctx)
    (positive : 0 < (store.read (readWord refs.half)).toNat)
    (different : scratch.key ≠ refs.half.key) :
    ((backwardRecord (services := services) role within sameWires refs scratch store).1.read
      (readWord refs.half)).toNat = (store.read (readWord refs.half)).toNat := by
  let a : Store ctx := (negativeRecord (services := services)
    role within sameWires scratch true refs.plus (reflectionBody within) store).1
  let b : Store ctx := (nativeRecord (services := services)
    role within sameWires scratch true (readWord refs.half) flagBody a).1
  let c : Store ctx := (nativeRecord (services := services)
    role within sameWires scratch true (readWord refs.half) flagBody b).1
  let d : Store ctx := (nativeRecord (services := services)
    role within sameWires scratch true (readWord refs.half) (lowBody within) c).1
  have first := negative_other_slot_value (services := services) role within sameWires scratch
    true refs.plus refs.half (reflectionBody within) store separate.plus_ne_half different
  have flagOne := native_slot_value (services := services) role within sameWires scratch true
    (readWord refs.half) flagBody a refs.half different
  have flagTwo := native_slot_value (services := services) role within sameWires scratch true
    (readWord refs.half) flagBody b refs.half different
  have low := native_slot_value (services := services) role within sameWires scratch true
    (readWord refs.half) (lowBody within) c refs.half different
  have beforeHalf : (d.read (readWord refs.half)).toNat =
      (store.read (readWord refs.half)).toNat :=
    low.trans (flagTwo.trans (flagOne.trans first))
  have positiveBefore : 0 < (d.read (readWord refs.half)).toNat := by
    rw [beforeHalf]
    exact positive
  change ((negativeRecord (services := services) role within sameWires scratch true refs.half
    (halfBody within) d).1.read (readWord refs.half)).toNat = _
  exact (negativeRecord_restores (services := services) role within sameWires scratch true
    refs.half (halfBody within) d positiveBefore different).trans beforeHalf

/-- The actual fresh reverse retains the restored plus value across every subsequent phase. -/
lemma fold_backward_plus_value (refs : Constants.Refs ctx (w + 1))
    (separate : Constants.Separate refs) (store : Store ctx)
    (positive : 0 < (store.read (readWord refs.plus)).toNat)
    (different : scratch.key ≠ refs.plus.key) :
    ((backwardRecord (services := services) role within sameWires refs scratch store).1.read
      (readWord refs.plus)).toNat = (store.read (readWord refs.plus)).toNat := by
  let a : Store ctx := (negativeRecord (services := services)
    role within sameWires scratch true refs.plus (reflectionBody within) store).1
  let b : Store ctx := (nativeRecord (services := services)
    role within sameWires scratch true (readWord refs.half) flagBody a).1
  let c : Store ctx := (nativeRecord (services := services)
    role within sameWires scratch true (readWord refs.half) flagBody b).1
  let d : Store ctx := (nativeRecord (services := services)
    role within sameWires scratch true (readWord refs.half) (lowBody within) c).1
  have first : (a.read (readWord refs.plus)).toNat =
      (store.read (readWord refs.plus)).toNat :=
    negativeRecord_restores (services := services) role within sameWires scratch true
      refs.plus (reflectionBody within) store positive different
  have flagOne := native_slot_value (services := services) role within sameWires scratch true
    (readWord refs.half) flagBody a refs.plus different
  have flagTwo := native_slot_value (services := services) role within sameWires scratch true
    (readWord refs.half) flagBody b refs.plus different
  have low := native_slot_value (services := services) role within sameWires scratch true
    (readWord refs.half) (lowBody within) c refs.plus different
  change ((negativeRecord (services := services) role within sameWires scratch true refs.half
    (halfBody within) d).1.read (readWord refs.plus)).toNat = _
  exact (negative_other_slot_value (services := services) role within sameWires scratch true
    refs.half refs.plus (halfBody within) d (Ne.symm separate.plus_ne_half) different).trans
      (low.trans (flagTwo.trans (flagOne.trans first)))

/-- Both new reverse paths read constants produced by the actual paid preparation. -/
lemma fold_backward_prepared_values (refs : Constants.Refs ctx (w + 1))
    (separate : Constants.Separate refs) (store : Store ctx)
    (scratchHalf : scratch.key ≠ refs.half.key) (scratchPlus : scratch.key ≠ refs.plus.key) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    let actual := (backwardRecord (services := services)
      role within sameWires refs scratch prepared).1
    (actual.read (readWord refs.plus)).toNat = (store.read refs.input).toNat + 1 ∧
      (actual.read (readWord refs.half)).toNat = (store.read refs.input).toNat / 2 + 1 := by
  let prepared : Store ctx :=
    (Constants.prepareStep (model := StoredBits.model services) refs store false).1
  have values : (prepared.read (readWord refs.plus)).toNat = (store.read refs.input).toNat + 1 ∧
      (prepared.read (readWord refs.half)).toNat = (store.read refs.input).toNat / 2 + 1 :=
    Constants.prepare_values (model := StoredBits.model services) refs separate store false
  have plusPositive : 0 < (prepared.read (readWord refs.plus)).toNat := by
    rw [values.1]
    omega
  have halfPositive : 0 < (prepared.read (readWord refs.half)).toNat := by
    rw [values.2]
    omega
  exact ⟨(fold_backward_plus_value (services := services) role within sameWires scratch
      refs separate prepared plusPositive scratchPlus).trans values.1,
    (fold_backward_half_value (services := services) role within sameWires scratch
      refs separate prepared halfPositive scratchHalf).trans values.2⟩

end

end Inversion.Runtime.FoldCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
