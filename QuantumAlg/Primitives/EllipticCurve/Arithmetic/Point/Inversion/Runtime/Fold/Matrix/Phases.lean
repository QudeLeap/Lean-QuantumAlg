/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.NativeWord

/-!
# Exact matrices of the actual paid Fold phases

Each equation interprets the existing fixed code at its true incoming Store.
The negative phases read the result of their actual paid mutation. Physical
placement retains the complete bank, including the external coherent control
and all dirty spectators. Mathematical values specify the selected native
word; they do not select or construct executable syntax.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldCode

noncomputable section

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (scratch : CWriteRef ctx .bit)

private lemma native_operator_of_word (backwards : Bool)
    (source : CInputRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) (separate : scratch.key ∉ source.storageKeys)
    (instructions : List (GateSpec (MAU.Addition.Gidney.encoding (width + 3))))
    (selected : StoredNative.word (FoldHalf.inputs source) body store = instructions)
    (environment : OracleModel.empty.Interpretation) :
    nativeOperator (services := services) role within sameWires scratch backwards source body
        store environment =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (if backwards then (FoldPlacement.word role within instructions).reverse
        else FoldPlacement.word role within instructions)).matrix environment := by
  let physical : List (GateSpec (RuntimeBank.prefixEncoding w)) →
      UnitaryOperator ctx.register := fun gates =>
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires gates).matrix environment
  have actual := fold_native_operator_word (services := services) role within sameWires scratch
    backwards source body store separate environment
  have word :
      (if backwards then
        (FoldPlacement.word role within (StoredNative.word (FoldHalf.inputs source)
          body store)).reverse
      else FoldPlacement.word role within (StoredNative.word (FoldHalf.inputs source)
        body store)) =
      (if backwards then (FoldPlacement.word role within instructions).reverse
      else FoldPlacement.word role within instructions) := by
    rw [selected]
  exact actual.trans (congrArg physical word)

/-- The paid negative half phase has its exact full-bank matrix in either fresh direction. -/
lemma fold_half_operator_matrix (backwards : Bool) (refs : Constants.Refs ctx (w + 1))
    (store : Store ctx) (value : Nat)
    (positive : 0 < value) (fits : value < 2 ^ (width + 3))
    (read : (store.read (readWord refs.half)).toNat = value)
    (separate : scratch.key ∉ (readWord refs.half).storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    negativeOperator (services := services) role within sameWires scratch backwards refs.half
        (halfBody within) store environment =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (if backwards then
          (FoldPlacement.word role within
            (MAU.Addition.Gidney.packedOffsetGates (width + 3)
              (MAU.Addition.Gidney.extendedNegatedPivot (width + 3) value))).reverse
        else FoldPlacement.word role within
          (MAU.Addition.Gidney.packedOffsetGates (width + 3)
            (MAU.Addition.Gidney.extendedNegatedPivot (width + 3) value)))).matrix
          environment := by
  exact native_operator_of_word (services := services) role within sameWires scratch backwards
    (readWord refs.half) (halfBody within)
    (Constants.Negative.negateStep (model := StoredBits.model services)
      refs.half store false).1 separate _
    (fold_half_source_word (services := services) within refs store value positive fits read)
    environment

/-- The restoring low phase uses the actual positive half read of its incoming Store. -/
lemma fold_low_operator_matrix (backwards : Bool) (refs : Constants.Refs ctx (w + 1))
    (store : Store ctx) (value : Nat)
    (read : (store.read (readWord refs.half)).toNat = value)
    (separate : scratch.key ∉ (readWord refs.half).storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    nativeOperator (services := services) role within sameWires scratch backwards
        (readWord refs.half) (lowBody within) store environment =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (if backwards then
          (FoldPlacement.word role within
            (MAU.Addition.Gidney.lowOffsetGates (width + 3)
              (MAU.Addition.Gidney.pivotWord (width + 3) value))).reverse
        else FoldPlacement.word role within
          (MAU.Addition.Gidney.lowOffsetGates (width + 3)
            (MAU.Addition.Gidney.pivotWord (width + 3) value)))).matrix environment := by
  exact native_operator_of_word (services := services) role within sameWires scratch backwards
    (readWord refs.half) (lowBody within) store separate _
    (fold_low_source_word within refs store value read) environment

/-- The real negative-plus mutation selects the complete internally controlled reflection. -/
lemma fold_reflection_operator_matrix (backwards : Bool) (refs : Constants.Refs ctx (w + 1))
    (store : Store ctx) (pivot : Fin (2 ^ (width + 3) + 1))
    (positive : 0 < pivot.val) (fits : pivot.val < 2 ^ (width + 3))
    (read : (store.read (readWord refs.plus)).toNat = pivot.val)
    (separate : scratch.key ∉ (readWord refs.plus).storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    negativeOperator (services := services) role within sameWires scratch backwards refs.plus
        (reflectionBody within) store environment =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (if backwards then
          (FoldPlacement.word role within
            (MAU.Addition.Gidney.biFlipGates (width + 3) pivot)).reverse
        else FoldPlacement.word role within
          (MAU.Addition.Gidney.biFlipGates (width + 3) pivot))).matrix environment := by
  exact native_operator_of_word (services := services) role within sameWires scratch backwards
    (readWord refs.plus) (reflectionBody within)
    (Constants.Negative.negateStep (model := StoredBits.model services)
      refs.plus store false).1 separate _
    (fold_reflection_source_word (services := services) within refs store pivot positive fits read)
    environment

/-- Each flag X retains its exact lowered matrix on all labels of the bank. -/
lemma fold_flag_operator_matrix (backwards : Bool)
    (source : CInputRef ctx (.unsignedWord ((w + 1) + 3))) (store : Store ctx)
    (separate : scratch.key ∉ source.storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    nativeOperator (services := services) role within sameWires scratch backwards source
        (flagBody (w := w) (width := width)) store environment =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (if backwards then
          (FoldPlacement.word role within [.x (MAU.Addition.Gidney.flagBit (width + 3))]).reverse
        else FoldPlacement.word role within
          [.x (MAU.Addition.Gidney.flagBit (width + 3))])).matrix environment := by
  exact native_operator_of_word (services := services) role within sameWires scratch backwards
    source (flagBody (w := w) (width := width)) store separate _
    (fold_flag_source_word source store) environment

end

end Inversion.Runtime.FoldCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
