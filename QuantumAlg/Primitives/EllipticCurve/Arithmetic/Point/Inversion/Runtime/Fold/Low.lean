/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Half

/-!
# Original low-word offsets from genuine common-width runtime cells

The same complete recursive HRS source-port body supplies positive low-word
restoration and the unextended negative reflection body. Only fixed widths
and source positions construct chunks; arithmetic values occur in proofs.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldLow

noncomputable section

open Execution EncodedBit GateSpec BinaryLabelEncoding FoldPorts
open ClassicalRoutines.CounterDispatch

/-- Every low native position refers to its true common-cell index, before source reversal. -/
def ports {width capacity : Nat} (within : width ≤ capacity) (index : Fin width) : Port capacity :=
  .source ⟨index.val, lt_of_lt_of_le index.isLt within⟩

/-- The entire original unextended word, with no dependence on a value or Store. -/
def chunks {width capacity : Nat} (within : width ≤ capacity) :
    List (StoredNative.Chunk (MAU.Addition.HRS.oneDirtyEncoding width) capacity) :=
  oneDirtyChunks width (ports within)

/-- Actual low positive bits equal the original fitted compile-time pivot's bits. -/
lemma positive_bits {ctx : RuntimeCtx .quantum} {width capacity : Nat}
    (within : width ≤ capacity) (source : CInputRef ctx (.unsignedWord capacity))
    (store : Store ctx) (value : Nat) (actual : (store.read source).toNat = value)
    (index : Fin width) :
    portValue (FoldHalf.inputs source) store (ports within index) =
      (MAU.Addition.Gidney.pivotWord width value).val.testBit index.val := by
  change (store.read (Constants.LowBits.input within source index)).toBool = _
  rw [Constants.LowBits.input_read, actual]
  simp only [MAU.Addition.Gidney.pivotWord, Nat.testBit_mod_two_pow,
    index.isLt, decide_true, Bool.true_and]

/-- The paid source reads select the literal original positive HRS word. -/
lemma word_positive {ctx : RuntimeCtx .quantum} {width capacity : Nat}
    (within : width ≤ capacity) (source : CInputRef ctx (.unsignedWord capacity))
    (store : Store ctx) (value : Nat) (actual : (store.read source).toNat = value) :
    StoredNative.word (FoldHalf.inputs source) (chunks within) store =
      MAU.Addition.HRS.oneDirtyGates width (MAU.Addition.Gidney.pivotWord width value) :=
  oneDirty_word width (ports within) (FoldHalf.inputs source) store _
    (positive_bits within source store value actual)

/-- Actual negative bits retain the smaller native representative without a narrowed reference. -/
lemma negative_bits {ctx : RuntimeCtx .quantum} {width capacity : Nat}
    (within : width ≤ capacity) (source : CInputRef ctx (.unsignedWord capacity))
    (store : Store ctx) (value : Nat) (positive : 0 < value) (fits : value < 2 ^ width)
    (actual : (store.read source).toNat = 2 ^ capacity - value) (index : Fin width) :
    portValue (FoldHalf.inputs source) store (ports within index) =
      (MAU.Addition.Gidney.negatedPivot width value).val.testBit index.val := by
  change (store.read (Constants.LowBits.input within source index)).toBool = _
  rw [Constants.LowBits.input_negative within source store value positive fits actual,
    MAU.Addition.Gidney.gidneyNegatedPivot_val width value positive]

/-- The real temporary negative cell selects the literal original unextended negative HRS word. -/
lemma word_negative {ctx : RuntimeCtx .quantum} {width capacity : Nat}
    (within : width ≤ capacity) (source : CInputRef ctx (.unsignedWord capacity))
    (store : Store ctx) (value : Nat) (positive : 0 < value) (fits : value < 2 ^ width)
    (actual : (store.read source).toNat = 2 ^ capacity - value) :
    StoredNative.word (FoldHalf.inputs source) (chunks within) store =
      MAU.Addition.HRS.oneDirtyGates width (MAU.Addition.Gidney.negatedPivot width value) :=
  oneDirty_word width (ports within) (FoldHalf.inputs source) store _
    (negative_bits within source store value positive fits actual)

/-- The restoring low offset uses the original flag-preserving physical product placement. -/
def lowChunks {width capacity : Nat} (within : width ≤ capacity) :
    List (StoredNative.Chunk (MAU.Addition.Gidney.encoding width) capacity) :=
  transform (fun gates => gates.map (GateSpec.prodRight bool)) (chunks within)

/-- This is literally the original positive low offset, on the complete arbitrary flag/helper. -/
lemma low_word {ctx : RuntimeCtx .quantum} {width capacity : Nat}
    (within : width ≤ capacity) (source : CInputRef ctx (.unsignedWord capacity))
    (store : Store ctx) (value : Nat) (actual : (store.read source).toNat = value) :
    StoredNative.word (FoldHalf.inputs source) (lowChunks within) store =
      MAU.Addition.Gidney.lowOffsetGates width (MAU.Addition.Gidney.pivotWord width value) := by
  unfold lowChunks
  rw [word_transform _ rfl (by intro first second; exact List.map_append),
    word_positive within source store value actual]
  rfl

end

end Inversion.Runtime.FoldLow

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
