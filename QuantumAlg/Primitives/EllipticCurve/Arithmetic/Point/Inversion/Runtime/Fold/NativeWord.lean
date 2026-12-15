/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Around

/-!
# Actual Fold source reads and complete placed native words

These equalities interpret fixed stored arms at their true incoming Stores.
Negative phases use the actual paid mutation result. Widths, physical roles
and source refs already determine every instruction before execution. The
mathematical values below occur only in statements about those fixed words.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldCode

noncomputable section

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)

/-- A fresh backward read reverses the already completely placed word selected at this Store. -/
lemma fold_directed_native_word (backwards : Bool)
    (source : CInputRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) :
    StoredNative.word (FoldHalf.inputs source) (nativeChunks role within backwards body) store =
      if backwards then
        (FoldPlacement.word role within (StoredNative.word (FoldHalf.inputs source)
          body store)).reverse
      else FoldPlacement.word role within (StoredNative.word (FoldHalf.inputs source)
        body store) := by
  cases backwards with
  | false => exact FoldPlacement.selected_word role within (FoldHalf.inputs source) body store
  | true =>
      have placed := FoldPlacement.selected_word role within (FoldHalf.inputs source) body store
      exact (StoredNative.word_reverse (FoldHalf.inputs source)
        (FoldPlacement.chunks role within body) store).trans
          (congrArg (List.reverse : List (GateSpec (RuntimeBank.prefixEncoding w)) → _) placed)

variable
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (scratch : CWriteRef ctx .bit)

/-- The actual paid operator has exactly the selected full-bank native word, with all labels. -/
lemma fold_native_operator_word (backwards : Bool)
    (source : CInputRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) (separate : scratch.key ∉ source.storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    nativeOperator (services := services) role within sameWires scratch backwards source body
        store environment =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (if backwards then
          (FoldPlacement.word role within
            (StoredNative.word (FoldHalf.inputs source) body store)).reverse
        else FoldPlacement.word role within
          (StoredNative.word (FoldHalf.inputs source) body store))).matrix environment := by
  let physical : List (GateSpec (RuntimeBank.prefixEncoding w)) →
      UnitaryOperator ctx.register := fun gates =>
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires gates).matrix environment
  have actual := StoredNative.operator_matrix (allowAllocation := false) (services := services)
    (QubitLayout.canonical _) sameWires (FoldHalf.inputs source) scratch
    (nativeChunks role within backwards body) store (fun _ => separate) environment
  exact actual.trans
    (congrArg physical (fold_directed_native_word role within backwards source body store))

variable (refs : Constants.Refs ctx (w + 1))

/-- The complete negative half word uses the real mutation result and a literal zero extra bit. -/
lemma fold_half_source_word (store : Store ctx) (value : Nat)
    (positive : 0 < value) (fits : value < 2 ^ (width + 3))
    (read : (store.read (readWord refs.half)).toNat = value) :
    StoredNative.word (FoldHalf.inputs (readWord refs.half)) (halfBody within)
        (Constants.Negative.negateStep (model := StoredBits.model services)
          refs.half store false).1 =
      MAU.Addition.Gidney.packedOffsetGates (width + 3)
        (MAU.Addition.Gidney.extendedNegatedPivot (width + 3) value) := by
  have positiveBefore : 0 < (store.read (readWord refs.half)).toNat := by
    rw [read]
    exact positive
  have actual :
      ((Constants.Negative.negateStep (model := StoredBits.model services)
        refs.half store false).1.read (readWord refs.half)).toNat =
          2 ^ ((w + 1) + 3) - value :=
    (Constants.Negative.negate_value (model := StoredBits.model services)
      refs.half store positiveBefore false).trans
        (congrArg (fun number : Nat => 2 ^ ((w + 1) + 3) - number) read)
  exact FoldHalf.word_negative (Nat.add_le_add_right within 3) (readWord refs.half)
    (Constants.Negative.negateStep (model := StoredBits.model services)
      refs.half store false).1 value positive fits actual

/-- The restoring low offset reads the actual positive half cell of its incoming Store. -/
lemma fold_low_source_word (store : Store ctx) (value : Nat)
    (read : (store.read (readWord refs.half)).toNat = value) :
    StoredNative.word (FoldHalf.inputs (readWord refs.half)) (lowBody within) store =
      MAU.Addition.Gidney.lowOffsetGates (width + 3)
        (MAU.Addition.Gidney.pivotWord (width + 3) value) :=
  FoldLow.low_word (Nat.add_le_add_right within 3) (readWord refs.half) store value read

/-- The actual negative-plus read selects the full original internally controlled reflection. -/
lemma fold_reflection_source_word (store : Store ctx) (pivot : Fin (2 ^ (width + 3) + 1))
    (positive : 0 < pivot.val) (fits : pivot.val < 2 ^ (width + 3))
    (read : (store.read (readWord refs.plus)).toNat = pivot.val) :
    StoredNative.word (FoldHalf.inputs (readWord refs.plus)) (reflectionBody within)
        (Constants.Negative.negateStep (model := StoredBits.model services)
          refs.plus store false).1 =
      MAU.Addition.Gidney.biFlipGates (width + 3) pivot := by
  have positiveBefore : 0 < (store.read (readWord refs.plus)).toNat := by
    rw [read]
    exact positive
  have actual :
      ((Constants.Negative.negateStep (model := StoredBits.model services)
        refs.plus store false).1.read (readWord refs.plus)).toNat =
          2 ^ ((w + 1) + 3) - pivot.val :=
    (Constants.Negative.negate_value (model := StoredBits.model services)
      refs.plus store positiveBefore false).trans
        (congrArg (fun number : Nat => 2 ^ ((w + 1) + 3) - number) read)
  exact FoldReflection.word_negative (Nat.add_le_add_right within 3)
    (Nat.le_add_left 3 width) (readWord refs.plus)
    (Constants.Negative.negateStep (model := StoredBits.model services)
      refs.plus store false).1 pivot positive fits actual

/-- Each flag remains its literal unconditional native instruction before external placement. -/
lemma fold_flag_source_word (source : CInputRef ctx (.unsignedWord ((w + 1) + 3)))
    (store : Store ctx) :
    StoredNative.word (FoldHalf.inputs source) (flagBody (w := w) (width := width)) store =
      [.x (MAU.Addition.Gidney.flagBit (width + 3))] := by
  simp only [flagBody, StoredNative.word, StoredNative.selected, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

end

end Inversion.Runtime.FoldCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
