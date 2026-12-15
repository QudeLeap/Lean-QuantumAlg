/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Output.Semantics

/-!
# Actual common-word values through the complete paid output correction

Both native directions retain the real flag, negative-plus reflection and
flag records. Each proof follows their returned Stores. Positive constants
are obtained from the four paid preparation operations, with source and
scratch separation supplied by their actual lexical ownership.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.OutputCode

noncomputable section

open Execution EncodedBit ClassicalRoutines.CounterDispatch

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- Actual output source copies and clears preserve every structural read disjoint from scratch. -/
lemma output_nativeRecord_read (backwards : Bool)
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : scratch.key ∉ observed.storageKeys) :
    (nativeRecord (services := services) role within sameWires refs scratch
      backwards body store).1.read observed = store.read observed :=
  StoredNative.record_other (allowAllocation := false) (QubitLayout.canonical _) sameWires
    (FoldHalf.inputs (readWord refs.plus)) scratch _ store observed separate

/-- Both real mutation pairs preserve every read separated from the plus cell and scratch. -/
lemma output_reflectionRecord_frame (backwards : Bool) (store : Store ctx)
    {shape : CShape} (observed : CInputRef ctx shape)
    (plusSeparate : refs.plus.key ∉ observed.storageKeys)
    (scratchSeparate : scratch.key ∉ observed.storageKeys) :
    (reflectionRecord (services := services) role within sameWires refs scratch
      backwards store).1.read observed = store.read observed := by
  let negative : Store ctx :=
    (Constants.Negative.negateStep (model := StoredBits.model services) refs.plus store false).1
  let native : Store ctx := (nativeRecord (services := services)
    role within sameWires refs scratch backwards (FoldCode.reflectionBody within) negative).1
  change (Constants.Negative.restoreStep (model := StoredBits.model services)
    refs.plus native false).1.read observed = store.read observed
  rw [Constants.Negative.restore_frame (model := StoredBits.model services)
    refs.plus native observed plusSeparate false]
  change (nativeRecord (services := services) role within sameWires refs scratch
    backwards (FoldCode.reflectionBody within) negative).1.read observed = store.read observed
  rw [output_nativeRecord_read (services := services) role within sameWires refs scratch
    backwards (FoldCode.reflectionBody within) negative observed scratchSeparate]
  exact Constants.Negative.negate_frame (model := StoredBits.model services)
    refs.plus store observed plusSeparate false

/-- The fresh restore reads the value actually retained by the complete output-native record. -/
lemma output_reflectionRecord_plus_value (backwards : Bool) (store : Store ctx)
    (positive : 0 < (store.read (readWord refs.plus)).toNat)
    (different : scratch.key ≠ refs.plus.key) :
    ((reflectionRecord (services := services) role within sameWires refs scratch
      backwards store).1.read (readWord refs.plus)).toNat =
        (store.read (readWord refs.plus)).toNat := by
  let negative : Store ctx :=
    (Constants.Negative.negateStep (model := StoredBits.model services) refs.plus store false).1
  let native : Store ctx := (nativeRecord (services := services)
    role within sameWires refs scratch backwards (FoldCode.reflectionBody within) negative).1
  change ((Constants.Negative.restoreStep (model := StoredBits.model services)
    refs.plus native false).1.read (readWord refs.plus)).toNat = _
  have actual : (native.read (readWord refs.plus)).toNat =
      2 ^ ((w + 1) + 3) - (store.read (readWord refs.plus)).toNat := by
    dsimp only [native]
    rw [output_nativeRecord_read (services := services) role within sameWires refs scratch
      backwards (FoldCode.reflectionBody within) negative (readWord refs.plus)
      (by simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using different)]
    exact Constants.Negative.negate_value (model := StoredBits.model services)
      refs.plus store positive false
  exact Constants.Negative.restore_value (model := StoredBits.model services)
    refs.plus native (store.read (readWord refs.plus)).toNat positive
    (store.read (readWord refs.plus)).toNat_lt actual false

/-- The full flag, reflection, flag record preserves separated old structural operands. -/
lemma output_correctionRecord_frame (backwards : Bool) (store : Store ctx)
    {shape : CShape} (observed : CInputRef ctx shape)
    (plusSeparate : refs.plus.key ∉ observed.storageKeys)
    (scratchSeparate : scratch.key ∉ observed.storageKeys) :
    (correctionRecord (services := services) role within sameWires refs scratch
      backwards store).1.read observed = store.read observed := by
  let first : Store ctx := (nativeRecord (services := services)
    role within sameWires refs scratch backwards FoldCode.flagBody store).1
  let middle : Store ctx := (reflectionRecord (services := services)
    role within sameWires refs scratch backwards first).1
  change (nativeRecord (services := services) role within sameWires refs scratch
    backwards FoldCode.flagBody middle).1.read observed = store.read observed
  rw [output_nativeRecord_read (services := services) role within sameWires refs scratch
    backwards FoldCode.flagBody middle observed scratchSeparate]
  change (reflectionRecord (services := services) role within sameWires refs scratch
    backwards first).1.read observed = store.read observed
  rw [output_reflectionRecord_frame (services := services) role within sameWires refs scratch
    backwards first observed plusSeparate scratchSeparate]
  exact output_nativeRecord_read (services := services) role within sameWires refs scratch
    backwards FoldCode.flagBody store observed scratchSeparate

/-- The actual original p operand survives either complete output-correction chronology. -/
lemma output_correctionRecord_input (backwards : Bool) (store : Store ctx)
    (separate : Constants.Separate refs)
    (scratchSeparate : scratch.key ∉ refs.input.storageKeys) :
    (correctionRecord (services := services) role within sameWires refs scratch
      backwards store).1.read refs.input = store.read refs.input :=
  output_correctionRecord_frame (services := services) role within sameWires refs scratch
    backwards store refs.input separate.input_avoids_plus scratchSeparate

/-- The real output mutation targets plus, while the separated half value stays readable. -/
lemma output_correctionRecord_half_value (backwards : Bool) (store : Store ctx)
    (separate : Constants.Separate refs) (different : scratch.key ≠ refs.half.key) :
    ((correctionRecord (services := services) role within sameWires refs scratch
      backwards store).1.read (readWord refs.half)).toNat =
        (store.read (readWord refs.half)).toNat :=
  congrArg (fun value : CShape.Value (.unsignedWord ((w + 1) + 3)) => value.toNat)
    (output_correctionRecord_frame (services := services) role within sameWires refs scratch
      backwards store (readWord refs.half)
      (by simpa only [readWord, CInputRef.storageKeys, List.mem_singleton]
        using separate.plus_ne_half)
      (by simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using different))

/-- The positive plus value is restored through both actual flag paths and the reflection. -/
lemma output_correctionRecord_plus_value (backwards : Bool) (store : Store ctx)
    (positive : 0 < (store.read (readWord refs.plus)).toNat)
    (different : scratch.key ≠ refs.plus.key) :
    ((correctionRecord (services := services) role within sameWires refs scratch
      backwards store).1.read (readWord refs.plus)).toNat =
        (store.read (readWord refs.plus)).toNat := by
  let first : Store ctx := (nativeRecord (services := services)
    role within sameWires refs scratch backwards FoldCode.flagBody store).1
  let middle : Store ctx := (reflectionRecord (services := services)
    role within sameWires refs scratch backwards first).1
  have scratchSeparate : scratch.key ∉ (readWord refs.plus).storageKeys := by
    simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using different
  have firstValue : (first.read (readWord refs.plus)).toNat =
      (store.read (readWord refs.plus)).toNat :=
    congrArg (fun value : CShape.Value (.unsignedWord ((w + 1) + 3)) => value.toNat)
      (output_nativeRecord_read (services := services) role within sameWires refs scratch
        backwards FoldCode.flagBody store (readWord refs.plus) scratchSeparate)
  have positiveBefore : 0 < (first.read (readWord refs.plus)).toNat := by
    rw [firstValue]
    exact positive
  have middleValue : (middle.read (readWord refs.plus)).toNat =
      (first.read (readWord refs.plus)).toNat :=
    output_reflectionRecord_plus_value (services := services) role within sameWires refs scratch
      backwards first positiveBefore different
  change ((nativeRecord (services := services) role within sameWires refs scratch
    backwards FoldCode.flagBody middle).1.read (readWord refs.plus)).toNat = _
  have lastValue := congrArg
    (fun value : CShape.Value (.unsignedWord ((w + 1) + 3)) => value.toNat)
    (output_nativeRecord_read (services := services) role within sameWires refs scratch
      backwards FoldCode.flagBody middle (readWord refs.plus) scratchSeparate)
  exact lastValue.trans (middleValue.trans firstValue)

/-- Real paid preparation supplies both values retained by the same complete output record. -/
lemma output_correction_prepared_values (backwards : Bool) (store : Store ctx)
    (separate : Constants.Separate refs) (scratchPlus : scratch.key ≠ refs.plus.key)
    (scratchHalf : scratch.key ≠ refs.half.key) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    let actual := (correctionRecord (services := services)
      role within sameWires refs scratch backwards prepared).1
    (actual.read (readWord refs.plus)).toNat = (store.read refs.input).toNat + 1 ∧
      (actual.read (readWord refs.half)).toNat = (store.read refs.input).toNat / 2 + 1 := by
  let prepared : Store ctx :=
    (Constants.prepareStep (model := StoredBits.model services) refs store false).1
  have values : (prepared.read (readWord refs.plus)).toNat = (store.read refs.input).toNat + 1 ∧
      (prepared.read (readWord refs.half)).toNat = (store.read refs.input).toNat / 2 + 1 :=
    Constants.prepare_values (model := StoredBits.model services) refs separate store false
  have positive : 0 < (prepared.read (readWord refs.plus)).toNat := by
    rw [values.1]
    omega
  exact ⟨(output_correctionRecord_plus_value (services := services)
      role within sameWires refs scratch backwards prepared positive scratchPlus).trans values.1,
    (output_correctionRecord_half_value (services := services) role within sameWires refs scratch
      backwards prepared separate scratchHalf).trans values.2⟩

end

end Inversion.Runtime.OutputCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
