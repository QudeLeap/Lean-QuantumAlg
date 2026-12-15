/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Low
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Control

/-!
# Fixed actual negative-plus reflection source ports

The original negative-offset word and target complement are both lowered
under the real retained Iter flag, with the original per-instruction dirty
work restored. External N control and whole-bank placement follow this
complete internal native lowering. The positive common cell is temporarily
mutated by two paid operations and restored by two fresh operations.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldReflection

noncomputable section

open Execution EncodedBit GateSpec BinaryLabelEncoding FoldPorts
open ClassicalRoutines.CounterDispatch

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

/-- Original unextended negative offset followed by the literal target-only complement. -/
def bodyChunks {width capacity : Nat} (within : width ≤ capacity) :
    List (StoredNative.Chunk (MAU.Addition.HRS.oneDirtyEncoding width) capacity) :=
  FoldLow.chunks within ++ [⟨none,
    (MAU.Addition.Gidney.complementGates width).map (GateSpec.prodLeft bool)⟩]

/-- Lower every original source instruction under the genuine retained Iter flag first. -/
def chunks {width capacity : Nat} (within : width ≤ capacity) (large : 3 ≤ width) :
    List (StoredNative.Chunk (MAU.Addition.Gidney.encoding width) capacity) :=
  transform (FoldControl.word width large) (bodyChunks within)

/-- Actual negative low bits and the fixed complement give the literal original complete body. -/
lemma body_word_negative {ctx : RuntimeCtx .quantum} {width capacity : Nat}
    (within : width ≤ capacity) (source : CInputRef ctx (.unsignedWord capacity))
    (store : Store ctx) (pivot : Fin (2 ^ width + 1)) (positive : 0 < pivot.val)
    (fits : pivot.val < 2 ^ width)
    (actual : (store.read source).toNat = 2 ^ capacity - pivot.val) :
    StoredNative.word (FoldHalf.inputs source) (bodyChunks within) store =
      MAU.Addition.Gidney.biFlipBodyGates width pivot := by
  rw [bodyChunks, StoredNative.word_append,
    FoldLow.word_negative within source store pivot.val positive fits actual]
  simp only [StoredNative.word, StoredNative.selected, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rfl

/-- The genuine source reads select exactly the original complete native bi-flip expansion. -/
lemma word_negative {ctx : RuntimeCtx .quantum} {width capacity : Nat}
    (within : width ≤ capacity) (large : 3 ≤ width)
    (source : CInputRef ctx (.unsignedWord capacity)) (store : Store ctx)
    (pivot : Fin (2 ^ width + 1)) (positive : 0 < pivot.val) (fits : pivot.val < 2 ^ width)
    (actual : (store.read source).toNat = 2 ^ capacity - pivot.val) :
    StoredNative.word (FoldHalf.inputs source) (chunks within large) store =
      MAU.Addition.Gidney.biFlipGates width pivot := by
  unfold chunks
  rw [word_transform _ rfl (FoldControl.word_append width large),
    body_word_negative within source store pivot positive fits actual]
  rw [MAU.Addition.Gidney.biFlipGates, dite_eq_right (by omega : ¬width ≤ 2)]
  rfl

private lemma plus_fits {width value : Nat} (fits : value < 2 ^ width) :
    value + 1 < 2 ^ (width + 3) := by
  have positive := Nat.two_pow_pos width
  rw [Nat.pow_add]
  norm_num
  omega

/-- The original p+1 pivot is obtained from the actual four-op preparation and two-op mutation. -/
lemma prepared_plus_word {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {width capacity : Nat} (within : width ≤ capacity) (refs : Constants.Refs ctx capacity)
    (separate : Constants.Separate refs) (store : Store ctx)
    (fits : (store.read refs.input).toNat < 2 ^ width) :
    StoredNative.word (FoldHalf.inputs (readWord refs.plus))
      (chunks (Nat.add_le_add_right within 3) (by omega))
      (Constants.Negative.negateStep (model := StoredBits.model services) refs.plus
        (Constants.prepareStep (model := StoredBits.model services) refs store false).1 false).1 =
      MAU.Addition.Gidney.biFlipGates (width + 3)
        (⟨(store.read refs.input).toNat + 1, by
          have bound := plus_fits fits; omega⟩ : Fin (2 ^ (width + 3) + 1)) := by
  let value : Nat := (store.read refs.input).toNat + 1
  let pivot : Fin (2 ^ (width + 3) + 1) := ⟨value, by
    have bound : value < 2 ^ (width + 3) := plus_fits fits
    omega⟩
  have positive : 0 < pivot.val := by change 0 < (store.read refs.input).toNat + 1; omega
  have fitted : pivot.val < 2 ^ (width + 3) := plus_fits fits
  exact word_negative (Nat.add_le_add_right within 3) (Nat.le_add_left 3 width)
    (readWord refs.plus)
    (Constants.Negative.negateStep (model := StoredBits.model services) refs.plus
      (Constants.prepareStep (model := StoredBits.model services) refs store false).1 false).1
    pivot positive fitted
    (Constants.Negative.negate_prepared_plus (model := StoredBits.model services)
      refs separate store false)

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {width capacity : Nat} (within : width ≤ capacity) (large : 3 ≤ width)
  (source : CInputRef ctx (.unsignedWord capacity))
  (physical : QubitLayout (MAU.Addition.Gidney.encoding width).width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (scratch : CWriteRef ctx .bit)

/-- Real scratch copies select the complete original internally controlled reflection word. -/
def code (allowAllocation : Bool := true) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  StoredNative.code (allowAllocation := allowAllocation) physical sameWires
    (FoldHalf.inputs source) scratch (chunks within large)

/-- Every path pays both scratch clears and the source copy of every optional chunk. -/
lemma code_classical_weight (allowAllocation : Bool)
    (path : (code (services := services) within large source physical sameWires scratch
      allowAllocation).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code within large source physical sameWires scratch allowAllocation).resourcePool path) =
        3 * StoredNative.optionalCount (chunks within large) :=
  StoredNative.code_classical_weight (allowAllocation := allowAllocation)
    physical sameWires (FoldHalf.inputs source) scratch _ path

/-- Exact complete CQ execution retains arbitrary classical, hidden and reference correlations. -/
lemma code_execute (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (allowAllocation : Bool := true) :
    (code within large source physical sameWires scratch allowAllocation).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (StoredNative.operator (allowAllocation := allowAllocation) (services := services)
          physical sameWires (FoldHalf.inputs source) scratch (chunks within large)
          entry.1 environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let actual := StoredNative.record (allowAllocation := allowAllocation)
              (services := services) physical sameWires (FoldHalf.inputs source) scratch
              (chunks within large) entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  StoredNative.code_execute (allowAllocation := allowAllocation)
    physical sameWires (FoldHalf.inputs source) scratch _ environment Reference state

/-- The actual paid reflection path preserves its real common-width plus cell. -/
lemma native_plus_read (within : width ≤ capacity) (refs : Constants.Refs ctx capacity)
    (physical : QubitLayout (MAU.Addition.Gidney.encoding (width + 3)).width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (scratch : CWriteRef ctx .bit) (different : scratch.key ≠ refs.plus.key)
    (store : Store ctx) :
    (StoredNative.record (allowAllocation := false) (services := services) physical sameWires
      (FoldHalf.inputs (readWord refs.plus)) scratch
      (chunks (Nat.add_le_add_right within 3) (Nat.le_add_left 3 width)) store).1.read
        (readWord refs.plus) = store.read (readWord refs.plus) :=
  StoredNative.record_other (allowAllocation := false) physical sameWires
    (FoldHalf.inputs (readWord refs.plus)) scratch _ store (readWord refs.plus)
    (by simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using different)

/-- The actual post-native fresh restore recovers p+1 from real preparation and separation. -/
lemma fresh_restore_prepared_plus (within : width ≤ capacity)
    (refs : Constants.Refs ctx capacity) (separate : Constants.Separate refs)
    (physical : QubitLayout (MAU.Addition.Gidney.encoding (width + 3)).width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (scratch : CWriteRef ctx .bit) (different : scratch.key ≠ refs.plus.key)
    (store : Store ctx) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    let negative := (Constants.Negative.negateStep (model := StoredBits.model services)
      refs.plus prepared false).1
    let native := (StoredNative.record (allowAllocation := false) (services := services)
      physical sameWires (FoldHalf.inputs (readWord refs.plus)) scratch
      (chunks (Nat.add_le_add_right within 3) (Nat.le_add_left 3 width)) negative).1
    ((Constants.Negative.restoreStep (model := StoredBits.model services)
      refs.plus native false).1.read (readWord refs.plus)).toNat =
        (store.read refs.input).toNat + 1 := by
  let prepared : Store ctx :=
    (Constants.prepareStep (model := StoredBits.model services) refs store false).1
  let negative : Store ctx :=
    (Constants.Negative.negateStep (model := StoredBits.model services)
      refs.plus prepared false).1
  let native : Store ctx :=
    (StoredNative.record (allowAllocation := false) (services := services)
      physical sameWires (FoldHalf.inputs (readWord refs.plus)) scratch
      (chunks (Nat.add_le_add_right within 3) (Nat.le_add_left 3 width)) negative).1
  let value : Nat := (store.read refs.input).toNat + 1
  change ((Constants.Negative.restoreStep (model := StoredBits.model services)
    refs.plus native false).1.read (readWord refs.plus)).toNat = value
  have positive : 0 < value := by dsimp only [value]; omega
  have fitted : value < 2 ^ (capacity + 3) := plus_fits (store.read refs.input).toNat_lt
  have actual : (native.read (readWord refs.plus)).toNat = 2 ^ (capacity + 3) - value := by
    dsimp only [native]
    rw [native_plus_read (services := services) within refs physical sameWires scratch different]
    exact Constants.Negative.negate_prepared_plus (model := StoredBits.model services)
      refs separate store false
  exact Constants.Negative.restore_value (model := StoredBits.model services)
    refs.plus native value positive fitted actual false

end

end Inversion.Runtime.FoldReflection

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
