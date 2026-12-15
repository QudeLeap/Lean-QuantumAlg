/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.OneDirty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Constants.LowBits
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Comparison.Gates

/-!
# Actual paid negative-half extended offset for the original Fold

The negative constant stays in its genuine common UInt L cell. Its low W
numeric bits feed fixed original HRS source ports; the extended numeric bit
W is literal zero even when W=L. The native constructor takes only widths
and fixed positions. Two paid operations mutate the real half cell before
its native consumer, and two fresh paid operations restore it afterwards.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldHalf

noncomputable section

open Execution EncodedBit GateSpec BinaryLabelEncoding FoldPorts
open ClassicalRoutines.CounterDispatch

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

/-- The extra comparison bit is fixed zero, with no source reference at that position. -/
def ports (width capacity : Nat) (within : width ≤ capacity)
    (index : Fin (1 + width)) : Port capacity :=
  if below : index.val < width then
    .source ⟨index.val, lt_of_lt_of_le below within⟩
  else .fixed false

/-- Preserve the real common-cell type and reverse only after choosing its actual index. -/
def inputs {ctx : RuntimeCtx .quantum} {capacity : Nat}
    (source : CInputRef ctx (.unsignedWord capacity)) (index : Fin capacity) :
    CInputRef ctx .bit := .wordBitGet source index.rev

/-- The original packing uses the existing flag as its real extended numeric bit. -/
def packed (width : Nat)
    (gates : List (GateSpec (MAU.Addition.HRS.oneDirtyEncoding (1 + width)))) :
    List (GateSpec (MAU.Addition.Gidney.encoding width)) :=
  gates.map (MAU.Addition.Gidney.packedPlacement width).placeGate

private lemma packed_append (width : Nat)
    (first second : List (GateSpec (MAU.Addition.HRS.oneDirtyEncoding (1 + width)))) :
    packed width (first ++ second) = packed width first ++ packed width second :=
  List.map_append

/-- The full original recursive extended-offset syntax, fixed independently of stored values. -/
def chunks (width capacity : Nat) (within : width ≤ capacity) :
    List (StoredNative.Chunk (MAU.Addition.Gidney.encoding width) capacity) :=
  transform (packed width) (oneDirtyChunks (1 + width) (ports width capacity within))

/-- Every low bit is the true smaller negative representative; the extra high bit remains zero. -/
lemma ports_read {ctx : RuntimeCtx .quantum} {width capacity : Nat}
    (within : width ≤ capacity) (source : CInputRef ctx (.unsignedWord capacity))
    (store : Store ctx) (value : Nat) (positive : 0 < value) (fits : value < 2 ^ width)
    (actual : (store.read source).toNat = 2 ^ capacity - value) (index : Fin (1 + width)) :
    portValue (inputs source) store (ports width capacity within index) =
      (MAU.Addition.Gidney.extendedNegatedPivot width value).val.testBit index.val := by
  by_cases below : index.val < width
  · rw [ports, dite_eq_left below]
    change (store.read (Constants.LowBits.input within source ⟨index.val, below⟩)).toBool = _
    rw [Constants.LowBits.input_negative within source store value positive fits actual]
    rw [MAU.Addition.Gidney.extendedNegatedPivot, prodEquiv_testBit_right
      (0 : Fin (2 ^ 1)) (MAU.Addition.Gidney.negatedPivot width value) ⟨index.val, below⟩,
      MAU.Addition.Gidney.gidneyNegatedPivot_val width value positive]
  · rw [ports, dite_eq_right below]
    change false = _
    have same : index.val = width := by have := index.isLt; omega
    rw [same]
    have high := prodEquiv_testBit_left (0 : Fin (2 ^ 1))
      (MAU.Addition.Gidney.negatedPivot width value) (0 : Fin 1)
    simpa [MAU.Addition.Gidney.extendedNegatedPivot] using high.symm

/-- Real low-bit reads select the literal original extended negative-offset native word. -/
lemma word_negative {ctx : RuntimeCtx .quantum} {width capacity : Nat}
    (within : width ≤ capacity) (source : CInputRef ctx (.unsignedWord capacity))
    (store : Store ctx) (value : Nat) (positive : 0 < value) (fits : value < 2 ^ width)
    (actual : (store.read source).toNat = 2 ^ capacity - value) :
    StoredNative.word (inputs source) (chunks width capacity within) store =
      MAU.Addition.Gidney.packedOffsetGates width
        (MAU.Addition.Gidney.extendedNegatedPivot width value) := by
  unfold chunks
  rw [word_transform _ rfl (packed_append width)]
  rw [oneDirty_word (1 + width) (ports width capacity within) (inputs source) store
    (MAU.Addition.Gidney.extendedNegatedPivot width value)
    (ports_read within source store value positive fits actual)]
  rfl

private lemma increment_fits {width value : Nat} (fits : value < 2 ^ width) :
    value + 1 < 2 ^ (width + 3) := by
  have positive := Nat.two_pow_pos width
  rw [Nat.pow_add]
  norm_num
  omega

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {width capacity : Nat}

/-- Four actual preparation operations and two real mutations supply the original p/2+1 word. -/
lemma prepared_half_word (within : width ≤ capacity) (refs : Constants.Refs ctx capacity)
    (separate : Constants.Separate refs) (store : Store ctx)
    (fits : (store.read refs.input).toNat < 2 ^ width) :
    StoredNative.word (inputs (readWord refs.half))
      (chunks (width + 3) (capacity + 3) (Nat.add_le_add_right within 3))
      (Constants.Negative.negateStep (model := StoredBits.model services) refs.half
        (Constants.prepareStep (model := StoredBits.model services) refs store false).1 false).1 =
      MAU.Addition.Gidney.packedOffsetGates (width + 3)
        (MAU.Addition.Gidney.extendedNegatedPivot (width + 3)
          ((store.read refs.input).toNat / 2 + 1)) := by
  have positive : 0 < (store.read refs.input).toNat / 2 + 1 := by omega
  have fitted : (store.read refs.input).toNat / 2 + 1 < 2 ^ (width + 3) :=
    increment_fits (lt_of_le_of_lt (Nat.div_le_self (store.read refs.input).toNat 2) fits)
  have actual := Constants.Negative.negate_prepared_half
    (model := StoredBits.model services) refs separate store false
  exact word_negative (Nat.add_le_add_right within 3) (readWord refs.half) _
    ((store.read refs.input).toNat / 2 + 1) positive fitted actual

variable (within : width ≤ capacity)
  (source : CInputRef ctx (.unsignedWord capacity))
  (physical : QubitLayout (MAU.Addition.Gidney.encoding width).width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (scratch : CWriteRef ctx .bit)

/-- Genuine supplied-scratch code performs every original native chunk and paid source read. -/
def code (allowAllocation : Bool := true) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  StoredNative.code (allowAllocation := allowAllocation) physical sameWires (inputs source)
    scratch (chunks width capacity within)

/-- Every actual path pays all optional copies and both clears, including inactive branches. -/
lemma code_classical_weight (allowAllocation : Bool)
    (path : (code (services := services) within source physical sameWires scratch
      allowAllocation).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code within source physical sameWires scratch allowAllocation).resourcePool path) =
        3 * StoredNative.optionalCount (chunks width capacity within) :=
  StoredNative.code_classical_weight (allowAllocation := allowAllocation)
    physical sameWires (inputs source) scratch _ path

/-- Complete CQ execution retains the true Store and every old/new chronological outcome. -/
lemma code_execute (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (allowAllocation : Bool := true) :
    (code within source physical sameWires scratch allowAllocation).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (StoredNative.operator (allowAllocation := allowAllocation) (services := services)
          physical sameWires (inputs source) scratch (chunks width capacity within)
          entry.1 environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let actual := StoredNative.record (allowAllocation := allowAllocation)
              (services := services) physical sameWires (inputs source) scratch
              (chunks width capacity within) entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  StoredNative.code_execute (allowAllocation := allowAllocation)
    physical sameWires (inputs source) scratch _ environment Reference state

/-- Scratch separation connects the real intermediate-store operator to the literal native word. -/
lemma operator_negative (store : Store ctx) (value : Nat) (positive : 0 < value)
    (fits : value < 2 ^ width)
    (actual : (store.read source).toNat = 2 ^ capacity - value)
    (separate : ∀ index, scratch.key ∉ (inputs source index).storageKeys)
    (environment : OracleModel.empty.Interpretation) (allowAllocation : Bool := true) :
    StoredNative.operator (allowAllocation := allowAllocation) (services := services)
        physical sameWires (inputs source) scratch (chunks width capacity within)
        store environment =
      (StoredWordInput.nativeAt physical sameWires
        (MAU.Addition.Gidney.packedOffsetGates width
          (MAU.Addition.Gidney.extendedNegatedPivot width value))).matrix environment := by
  rw [StoredNative.operator_matrix (allowAllocation := allowAllocation)
    _ sameWires _ scratch _ store separate environment,
    word_negative within source store value positive fits actual]

/-- The actual complete paid native path preserves its genuine common-width source cell. -/
lemma native_half_read (within : width ≤ capacity) (refs : Constants.Refs ctx capacity)
    (physical : QubitLayout (MAU.Addition.Gidney.encoding (width + 3)).width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (scratch : CWriteRef ctx .bit) (different : scratch.key ≠ refs.half.key)
    (store : Store ctx) :
    (StoredNative.record (allowAllocation := false) (services := services) physical sameWires
      (inputs (readWord refs.half)) scratch
      (chunks (width + 3) (capacity + 3) (Nat.add_le_add_right within 3)) store).1.read
        (readWord refs.half) = store.read (readWord refs.half) :=
  StoredNative.record_other (allowAllocation := false) physical sameWires
    (inputs (readWord refs.half)) scratch _ store (readWord refs.half)
    (by simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using different)

/-- The actual post-native fresh restore recovers floor(p/2)+1 from preparation and separation.
No assumption that an arbitrary inserted circuit restores a slot is used. -/
lemma fresh_restore_prepared_half (within : width ≤ capacity)
    (refs : Constants.Refs ctx capacity) (separate : Constants.Separate refs)
    (physical : QubitLayout (MAU.Addition.Gidney.encoding (width + 3)).width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (scratch : CWriteRef ctx .bit) (different : scratch.key ≠ refs.half.key)
    (store : Store ctx) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    let negative := (Constants.Negative.negateStep (model := StoredBits.model services)
      refs.half prepared false).1
    let native := (StoredNative.record (allowAllocation := false) (services := services)
      physical sameWires (inputs (readWord refs.half)) scratch
      (chunks (width + 3) (capacity + 3) (Nat.add_le_add_right within 3)) negative).1
    ((Constants.Negative.restoreStep (model := StoredBits.model services)
      refs.half native false).1.read (readWord refs.half)).toNat =
        (store.read refs.input).toNat / 2 + 1 := by
  let prepared : Store ctx :=
    (Constants.prepareStep (model := StoredBits.model services) refs store false).1
  let negative : Store ctx :=
    (Constants.Negative.negateStep (model := StoredBits.model services)
      refs.half prepared false).1
  let native : Store ctx :=
    (StoredNative.record (allowAllocation := false) (services := services)
      physical sameWires (inputs (readWord refs.half)) scratch
      (chunks (width + 3) (capacity + 3) (Nat.add_le_add_right within 3)) negative).1
  let value : Nat := (store.read refs.input).toNat / 2 + 1
  change ((Constants.Negative.restoreStep (model := StoredBits.model services)
    refs.half native false).1.read (readWord refs.half)).toNat = value
  have positive : 0 < value := by dsimp only [value]; omega
  have fitted : value < 2 ^ (capacity + 3) :=
    increment_fits (lt_of_le_of_lt (Nat.div_le_self (store.read refs.input).toNat 2)
      (store.read refs.input).toNat_lt)
  have actual : (native.read (readWord refs.half)).toNat = 2 ^ (capacity + 3) - value := by
    dsimp only [native]
    rw [native_half_read (services := services) within refs physical sameWires scratch different]
    exact Constants.Negative.negate_prepared_half (model := StoredBits.model services)
      refs separate store false
  exact Constants.Negative.restore_value (model := StoredBits.model services)
    refs.half native value positive fitted actual false

/-- The real half slot is mutated, consumed by the complete fixed extended native body, then
restored by two fresh forward operations. All source bits retain the original common width. -/
def aroundHalfCode (within : width ≤ capacity) (refs : Constants.Refs ctx capacity)
    (physical : QubitLayout (MAU.Addition.Gidney.encoding (width + 3)).width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (scratch : CWriteRef ctx .bit) : Circuit (StoredBits.model services) ctx ctx false :=
  Constants.Negative.aroundCode refs.half
    (code (Nat.add_le_add_right within 3) (readWord refs.half) physical sameWires scratch false)

/-- The actual complete path retains both mutate operations and both fresh restore operations. -/
lemma aroundHalf_eventTrace_length (within : width ≤ capacity)
    (refs : Constants.Refs ctx capacity)
    (physical : QubitLayout (MAU.Addition.Gidney.encoding (width + 3)).width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (scratch : CWriteRef ctx .bit)
    (path : (aroundHalfCode (services := services) within refs physical sameWires scratch).Path) :
    ((aroundHalfCode within refs physical sameWires scratch).eventTrace path).length =
      2 + ((code (Nat.add_le_add_right within 3) (readWord refs.half) physical sameWires
        scratch false).eventTrace path.2.1).length + 2 :=
  Constants.Negative.around_eventTrace_length (model := StoredBits.model services)
    (width := capacity + 3) refs.half
    (code (services := services) (Nat.add_le_add_right within 3) (readWord refs.half)
      physical sameWires scratch false) path

end

end Inversion.Runtime.FoldHalf

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
