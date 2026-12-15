/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Output.NativeWord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Output.Values
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.NativeWord
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Semantics

/-!
# Exact matrices of the real output correction and its fresh reverse

The reflection reads the plus cell after the preceding actual flag record
and after its real paid negation. The last flag acts at the actual returned
Store. The equations preserve complete bank labels and exact phases; the
classical histories are produced in forward time in both directions.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.OutputCode

noncomputable section

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

private lemma native_operator_of_word (backwards : Bool)
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) (separate : scratch.key ∉ (readWord refs.plus).storageKeys)
    (instructions : List (GateSpec (MAU.Addition.Gidney.encoding (width + 3))))
    (selected : StoredNative.word (FoldHalf.inputs (readWord refs.plus)) body store = instructions)
    (environment : OracleModel.empty.Interpretation) :
    nativeOperator (services := services) role within sameWires refs scratch backwards body
        store environment =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (if backwards then (word role within instructions).reverse
        else word role within instructions)).matrix environment := by
  let physical : List (GateSpec (RuntimeBank.prefixEncoding w)) →
      UnitaryOperator ctx.register := fun gates =>
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires gates).matrix environment
  have actual := output_native_operator_word (services := services) role within refs sameWires
    scratch backwards body store separate environment
  have chosen :
      (if backwards then
        (word role within (StoredNative.word (FoldHalf.inputs (readWord refs.plus))
          body store)).reverse
      else word role within (StoredNative.word (FoldHalf.inputs (readWord refs.plus))
        body store)) =
      (if backwards then (word role within instructions).reverse
      else word role within instructions) := by
    rw [selected]
  exact actual.trans (congrArg physical chosen)

/-- Each true paid output flag phase retains the original exact full-bank matrix. -/
lemma output_flag_operator_matrix (backwards : Bool) (store : Store ctx)
    (separate : scratch.key ∉ (readWord refs.plus).storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    nativeOperator (services := services) role within sameWires refs scratch backwards
        FoldCode.flagBody store environment =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (if backwards then
          (word role within [.x (MAU.Addition.Gidney.flagBit (width + 3))]).reverse
        else word role within [.x (MAU.Addition.Gidney.flagBit (width + 3))])).matrix
          environment := by
  exact native_operator_of_word (services := services) role within sameWires refs scratch
    backwards FoldCode.flagBody store separate _
    (FoldCode.fold_flag_source_word (readWord refs.plus) store) environment

/-- The actual output negation selects the original internally controlled reflection matrix. -/
lemma output_reflection_operator_matrix (backwards : Bool) (store : Store ctx)
    (pivot : Fin (2 ^ (width + 3) + 1))
    (positive : 0 < pivot.val) (fits : pivot.val < 2 ^ (width + 3))
    (read : (store.read (readWord refs.plus)).toNat = pivot.val)
    (separate : scratch.key ∉ (readWord refs.plus).storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    reflectionOperator (services := services) role within sameWires refs scratch backwards
        store environment =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (if backwards then
          (word role within (MAU.Addition.Gidney.biFlipGates (width + 3) pivot)).reverse
        else word role within (MAU.Addition.Gidney.biFlipGates (width + 3) pivot))).matrix
          environment := by
  exact native_operator_of_word (services := services) role within sameWires refs scratch
    backwards (FoldCode.reflectionBody within)
    (Constants.Negative.negateStep (model := StoredBits.model services)
      refs.plus store false).1 separate _
    (FoldCode.fold_reflection_source_word (services := services)
      within refs store pivot positive fits read) environment

private def flagStore (backwards : Bool) (store : Store ctx) : Store ctx :=
  (nativeRecord (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch backwards FoldCode.flagBody store).1

private def reflectionNextStore (backwards : Bool) (store : Store ctx) : Store ctx :=
  @Prod.fst (Store ctx)
    ((reflectionCode (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch backwards).Path)
    (reflectionRecord (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch backwards store)

private lemma flagStore_plus_value (backwards : Bool) (store : Store ctx)
    (separate : scratch.key ∉ (readWord refs.plus).storageKeys) :
    ((flagStore (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch backwards store).read (readWord refs.plus)).toNat =
        (store.read (readWord refs.plus)).toNat := by
  have actual := output_nativeRecord_read (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch backwards
    FoldCode.flagBody store (readWord refs.plus) separate
  exact congrArg (fun value : CShape.Value (.unsignedWord ((w + 1) + 3)) => value.toNat) actual

private def correctionProduct (backwards : Bool)
    (environment : OracleModel.empty.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  let first : Store ctx := flagStore (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch backwards store
  let middle : Store ctx := reflectionNextStore (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch backwards first
  nativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch backwards FoldCode.flagBody middle environment *
    reflectionOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch backwards first environment *
    nativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch backwards FoldCode.flagBody store environment

private def correctionWordMatrix (backwards : Bool) (pivot : Fin (2 ^ (width + 3) + 1))
    (environment : OracleModel.empty.Interpretation) : UnitaryOperator ctx.register :=
  (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
    (if backwards then
      (word role within
        (([.x (MAU.Addition.Gidney.flagBit (width + 3))] ++
          MAU.Addition.Gidney.biFlipGates (width + 3) pivot) ++
          [.x (MAU.Addition.Gidney.flagBit (width + 3))])).reverse
    else word role within
      (([.x (MAU.Addition.Gidney.flagBit (width + 3))] ++
        MAU.Addition.Gidney.biFlipGates (width + 3) pivot) ++
        [.x (MAU.Addition.Gidney.flagBit (width + 3))]))).matrix environment

private lemma correctionOperator_product (backwards : Bool)
    (environment : OracleModel.empty.Interpretation) :
    (fun store : Store ctx => correctionOperator (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch backwards store environment) =
      correctionProduct (w := w) (width := width) (ctx := ctx) (services := services)
        role within sameWires refs scratch backwards environment := by
  funext store
  rfl

private lemma correctionProduct_matrix (backwards : Bool) (store : Store ctx)
    (pivot : Fin (2 ^ (width + 3) + 1))
    (positive : 0 < pivot.val) (fits : pivot.val < 2 ^ (width + 3))
    (read : (store.read (readWord refs.plus)).toNat = pivot.val)
    (separate : scratch.key ∉ (readWord refs.plus).storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    correctionProduct (w := w) (width := width) (ctx := ctx) (services := services)
        role within sameWires refs scratch backwards environment store =
      correctionWordMatrix (w := w) (width := width) (ctx := ctx)
        role within sameWires backwards pivot environment := by
  let first : Store ctx := flagStore (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch backwards store
  let middle : Store ctx := reflectionNextStore (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch backwards first
  have firstRead : (first.read (readWord refs.plus)).toNat = pivot.val :=
    (flagStore_plus_value (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch backwards store separate).trans read
  have firstMatrix := output_flag_operator_matrix (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch backwards store separate environment
  have reflectionMatrix := output_reflection_operator_matrix (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch backwards first pivot positive fits
    firstRead separate environment
  have lastMatrix := output_flag_operator_matrix (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch backwards middle separate environment
  change nativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch backwards FoldCode.flagBody middle environment *
    reflectionOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch backwards first environment *
    nativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch backwards FoldCode.flagBody store environment = _
  have reflectionFlag := congrArg₂
    (fun first second : UnitaryOperator ctx.register => first * second)
    lastMatrix reflectionMatrix
  have product := congrArg₂
    (fun first second : UnitaryOperator ctx.register => first * second)
    reflectionFlag firstMatrix
  refine product.trans ?_
  cases backwards <;>
    simp only [correctionWordMatrix, Bool.false_eq_true, ↓reduceIte, output_word_append,
      List.reverse_append, StoredWordInput.nativeAt_append_matrix, mul_assoc]

/-- The two actual flags and reflection have the exact original word or its fresh reverse. -/
lemma output_correction_operator_matrix (backwards : Bool) (store : Store ctx)
    (pivot : Fin (2 ^ (width + 3) + 1))
    (positive : 0 < pivot.val) (fits : pivot.val < 2 ^ (width + 3))
    (read : (store.read (readWord refs.plus)).toNat = pivot.val)
    (separate : scratch.key ∉ (readWord refs.plus).storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    correctionOperator (services := services) role within sameWires refs scratch backwards
        store environment =
      correctionWordMatrix (w := w) (width := width) (ctx := ctx)
        role within sameWires backwards pivot environment := by
  exact (congrFun (correctionOperator_product (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch backwards environment) store).trans
      (correctionProduct_matrix (w := w) (width := width) (ctx := ctx) (services := services)
        role within sameWires refs scratch backwards store pivot positive fits read separate
        environment)

end

end Inversion.Runtime.OutputCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
