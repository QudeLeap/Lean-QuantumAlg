/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Store
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Matrix.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Matrix.Adjoint
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Matrix.Phases
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Semantics
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Semantics

/-!
# Exact complete Fold reversal at actual returned Stores

The fresh reverse first negates and reads plus for reflection, then executes
both actual flags, reads half for the low offset, and finally negates and reads
half. The complete physical word is reversed after placement. The adjacent
pair result below retains the real forward returned Store; it says nothing
about a phase inserted between the two calls or about reversing classical history.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldCode

noncomputable section

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

private def backwardStores (store : Store ctx) :
    Store ctx × Store ctx × Store ctx × Store ctx :=
  let a := negativeStore (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires scratch true refs.plus
    (reflectionBody (w := w) (width := width) within) store
  let b := nativeStore (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires scratch true (readWord refs.half) (flagBody (w := w) (width := width)) a
  let c := nativeStore (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires scratch true (readWord refs.half) (flagBody (w := w) (width := width)) b
  let d := nativeStore (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires scratch true (readWord refs.half)
    (lowBody (w := w) (width := width) within) c
  (a, b, c, d)

private def backwardPhases (environment : OracleModel.empty.Interpretation)
    (store a b c d : Store ctx) : UnitaryOperator ctx.register :=
  negativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires scratch true refs.half (halfBody (w := w) (width := width) within)
      d environment *
    nativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires scratch true (readWord refs.half)
      (lowBody (w := w) (width := width) within) c environment *
    nativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires scratch true (readWord refs.half)
      (flagBody (w := w) (width := width)) b environment *
    nativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires scratch true (readWord refs.half)
      (flagBody (w := w) (width := width)) a environment *
    negativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires scratch true refs.plus
      (reflectionBody (w := w) (width := width) within) store environment

private def backwardProduct (environment : OracleModel.empty.Interpretation)
    (store : Store ctx) : UnitaryOperator ctx.register :=
  let stages := backwardStores (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch store
  backwardPhases (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch environment store
      stages.1 stages.2.1 stages.2.2.1 stages.2.2.2

private lemma backwardOperator_product (environment : OracleModel.empty.Interpretation) :
    (fun store : Store ctx => backwardOperator (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch store environment) =
      backwardProduct (w := w) (width := width) (ctx := ctx) (services := services)
        role within sameWires refs scratch environment := by
  funext store
  rfl

private lemma backwardStores_low_value (separate : Constants.Separate refs)
    (store : Store ctx) (scratchHalf : scratch.key ≠ refs.half.key) :
    ((backwardStores (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch store).2.2.1.read (readWord refs.half)).toNat =
        (store.read (readWord refs.half)).toNat := by
  let stages := backwardStores (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch store
  let a : Store ctx := stages.1
  let b : Store ctx := stages.2.1
  have halfA := negativeStore_other_slot_value (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch true refs.plus refs.half
    (reflectionBody (w := w) (width := width) within) store separate.plus_ne_half scratchHalf
  have halfB := nativeStore_slot_value (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch true (readWord refs.half)
    (flagBody (w := w) (width := width)) a refs.half scratchHalf
  have halfC := nativeStore_slot_value (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch true (readWord refs.half)
    (flagBody (w := w) (width := width)) b refs.half scratchHalf
  exact halfC.trans (halfB.trans halfA)

private lemma backwardStores_finalHalf_value (separate : Constants.Separate refs)
    (store : Store ctx) (scratchHalf : scratch.key ≠ refs.half.key) :
    ((backwardStores (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch store).2.2.2.read (readWord refs.half)).toNat =
        (store.read (readWord refs.half)).toNat := by
  let stages := backwardStores (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch store
  let c : Store ctx := stages.2.2.1
  have halfD := nativeStore_slot_value (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch true (readWord refs.half)
    (lowBody (w := w) (width := width) within) c refs.half scratchHalf
  exact halfD.trans (backwardStores_low_value (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch separate store scratchHalf)

private lemma backwardMatrices_word (halfValue : Nat)
    (reflectionPivot : Fin (2 ^ (width + 3) + 1))
    (environment : OracleModel.empty.Interpretation) :
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within
        (MAU.Addition.Gidney.packedOffsetGates (width + 3)
          (MAU.Addition.Gidney.extendedNegatedPivot (width + 3) halfValue))).reverse).matrix
        environment *
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within
        (MAU.Addition.Gidney.lowOffsetGates (width + 3)
          (MAU.Addition.Gidney.pivotWord (width + 3) halfValue))).reverse).matrix environment *
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within
        [.x (MAU.Addition.Gidney.flagBit (width + 3))]).reverse).matrix environment *
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within
        [.x (MAU.Addition.Gidney.flagBit (width + 3))]).reverse).matrix environment *
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within
        (MAU.Addition.Gidney.biFlipGates (width + 3) reflectionPivot)).reverse).matrix environment =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (forwardWord (w := w) (width := width) role within
          halfValue reflectionPivot).reverse).matrix
        environment := by
  simp only [forwardWord, FoldPlacement.word_append, List.reverse_append,
    StoredWordInput.nativeAt_append_matrix, mul_assoc]

private lemma backwardMiddle_matrix (a b c : Store ctx) (halfValue : Nat)
    (lowRead : (c.read (readWord refs.half)).toNat = halfValue)
    (scratchHalf : scratch.key ≠ refs.half.key)
    (environment : OracleModel.empty.Interpretation) :
    nativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires scratch true (readWord refs.half)
      (lowBody (w := w) (width := width) within) c environment *
    nativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires scratch true (readWord refs.half)
      (flagBody (w := w) (width := width)) b environment *
    nativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires scratch true (readWord refs.half)
      (flagBody (w := w) (width := width)) a environment =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within
        (MAU.Addition.Gidney.lowOffsetGates (width + 3)
          (MAU.Addition.Gidney.pivotWord (width + 3) halfValue))).reverse).matrix environment *
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within
        [.x (MAU.Addition.Gidney.flagBit (width + 3))]).reverse).matrix environment *
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within
        [.x (MAU.Addition.Gidney.flagBit (width + 3))]).reverse).matrix environment := by
  have halfSeparate : scratch.key ∉ (readWord refs.half).storageKeys := by
    simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using scratchHalf
  have lowMatrix := fold_low_operator_matrix (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch true refs c halfValue lowRead
    halfSeparate environment
  have secondFlagMatrix := fold_flag_operator_matrix (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch true (readWord refs.half) b
    halfSeparate environment
  have firstFlagMatrix := fold_flag_operator_matrix (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch true (readWord refs.half) a
    halfSeparate environment
  have firstTwo := congrArg₂ (fun x y : UnitaryOperator ctx.register => x * y)
    lowMatrix secondFlagMatrix
  exact congrArg₂ (fun x y : UnitaryOperator ctx.register => x * y)
    firstTwo firstFlagMatrix

private lemma backwardPhases_matrix (store a b c d : Store ctx)
    (halfValue : Nat) (reflectionPivot : Fin (2 ^ (width + 3) + 1))
    (halfPositive : 0 < halfValue) (halfFits : halfValue < 2 ^ (width + 3))
    (plusPositive : 0 < reflectionPivot.val) (plusFits : reflectionPivot.val < 2 ^ (width + 3))
    (lowRead : (c.read (readWord refs.half)).toNat = halfValue)
    (finalHalfRead : (d.read (readWord refs.half)).toNat = halfValue)
    (plusRead : (store.read (readWord refs.plus)).toNat = reflectionPivot.val)
    (scratchHalf : scratch.key ≠ refs.half.key) (scratchPlus : scratch.key ≠ refs.plus.key)
    (environment : OracleModel.empty.Interpretation) :
    backwardPhases (w := w) (width := width) (ctx := ctx) (services := services)
        role within sameWires refs scratch environment store a b c d =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (forwardWord (w := w) (width := width) role within
          halfValue reflectionPivot).reverse).matrix
        environment := by
  have halfSeparate : scratch.key ∉ (readWord refs.half).storageKeys := by
    simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using scratchHalf
  have plusSeparate : scratch.key ∉ (readWord refs.plus).storageKeys := by
    simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using scratchPlus
  have halfMatrix := fold_half_operator_matrix (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch true refs d halfValue halfPositive
    halfFits finalHalfRead halfSeparate environment
  have reflectionMatrix := fold_reflection_operator_matrix (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch true refs store reflectionPivot
    plusPositive plusFits plusRead plusSeparate environment
  have middleMatrix := backwardMiddle_matrix (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch a b c halfValue lowRead
    scratchHalf environment
  exact measured_five_factor_matrix halfMatrix middleMatrix reflectionMatrix
    (backwardMatrices_word (w := w) (width := width) (ctx := ctx)
      role within sameWires halfValue reflectionPivot environment)

private lemma backwardProduct_matrix (separate : Constants.Separate refs) (store : Store ctx)
    (halfValue : Nat) (reflectionPivot : Fin (2 ^ (width + 3) + 1))
    (halfPositive : 0 < halfValue) (halfFits : halfValue < 2 ^ (width + 3))
    (plusPositive : 0 < reflectionPivot.val) (plusFits : reflectionPivot.val < 2 ^ (width + 3))
    (halfRead : (store.read (readWord refs.half)).toNat = halfValue)
    (plusRead : (store.read (readWord refs.plus)).toNat = reflectionPivot.val)
    (scratchHalf : scratch.key ≠ refs.half.key) (scratchPlus : scratch.key ≠ refs.plus.key)
    (environment : OracleModel.empty.Interpretation) :
    backwardProduct (w := w) (width := width) (ctx := ctx) (services := services)
        role within sameWires refs scratch environment store =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (forwardWord (w := w) (width := width) role within
          halfValue reflectionPivot).reverse).matrix
        environment := by
  let stages := backwardStores (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch store
  let a : Store ctx := stages.1
  let b : Store ctx := stages.2.1
  let c : Store ctx := stages.2.2.1
  let d : Store ctx := stages.2.2.2
  have lowRead : (c.read (readWord refs.half)).toNat = halfValue :=
    (backwardStores_low_value (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch separate store scratchHalf).trans halfRead
  have finalHalfRead : (d.read (readWord refs.half)).toNat = halfValue :=
    (backwardStores_finalHalf_value (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch separate store scratchHalf).trans halfRead
  exact backwardPhases_matrix (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch store a b c d halfValue reflectionPivot
    halfPositive halfFits plusPositive plusFits lowRead finalHalfRead plusRead
    scratchHalf scratchPlus environment

/-- The complete fresh reverse has the adjoint of the selected full five-block physical word. -/
lemma fold_backward_operator_adjoint (separate : Constants.Separate refs) (store : Store ctx)
    (halfValue : Nat) (reflectionPivot : Fin (2 ^ (width + 3) + 1))
    (halfPositive : 0 < halfValue) (halfFits : halfValue < 2 ^ (width + 3))
    (plusPositive : 0 < reflectionPivot.val) (plusFits : reflectionPivot.val < 2 ^ (width + 3))
    (halfRead : (store.read (readWord refs.half)).toNat = halfValue)
    (plusRead : (store.read (readWord refs.plus)).toNat = reflectionPivot.val)
    (scratchHalf : scratch.key ≠ refs.half.key) (scratchPlus : scratch.key ≠ refs.plus.key)
    (environment : OracleModel.empty.Interpretation) :
    backwardOperator (w := w) (width := width) (ctx := ctx) (services := services)
        role within sameWires refs scratch store environment =
      star (forwardWordMatrix (w := w) (width := width) (ctx := ctx)
        role within sameWires halfValue reflectionPivot environment) := by
  have selected := (congrFun (backwardOperator_product (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch environment) store).trans
      (backwardProduct_matrix (w := w) (width := width) (ctx := ctx) (services := services)
        role within sameWires refs scratch separate store halfValue reflectionPivot
        halfPositive halfFits plusPositive plusFits halfRead plusRead scratchHalf scratchPlus
        environment)
  exact selected.trans (fold_bankWord_reverse_matrix (w := w) (ctx := ctx) sameWires
    (forwardWord (w := w) (width := width) role within halfValue reflectionPivot) environment)

end

end Inversion.Runtime.FoldCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
