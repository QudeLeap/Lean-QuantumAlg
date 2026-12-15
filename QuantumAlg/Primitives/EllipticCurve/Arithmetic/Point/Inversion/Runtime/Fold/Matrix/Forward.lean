/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Matrix.Phases
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Store
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Matrix.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Semantics
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Semantics

/-!
# Exact full-bank matrix of the five actual forward Fold phases

The restoring low offset and the final reflection read the Stores returned
by the preceding actual records. Both flag instructions remain in the word.
The equality retains the external control and every dirty spectator, with
the exact phase of the emitted native instructions.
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

private def forwardStores (store : Store ctx) :
    Store ctx × Store ctx × Store ctx × Store ctx := by
  let a : Store ctx := negativeStore (w := w) (width := width) (ctx := ctx)
    (services := services)
    role within sameWires scratch false refs.half (halfBody (w := w) (width := width) within) store
  let b : Store ctx := nativeStore (w := w) (width := width) (ctx := ctx)
    (services := services)
    role within sameWires scratch false (readWord refs.half)
      (lowBody (w := w) (width := width) within) a
  let c : Store ctx := nativeStore (w := w) (width := width) (ctx := ctx)
    (services := services)
    role within sameWires scratch false (readWord refs.half) (flagBody (w := w) (width := width)) b
  let d : Store ctx := nativeStore (w := w) (width := width) (ctx := ctx)
    (services := services)
    role within sameWires scratch false (readWord refs.half) (flagBody (w := w) (width := width)) c
  exact (a, b, c, d)

private def forwardPhases (environment : OracleModel.empty.Interpretation)
    (store a b c d : Store ctx) : UnitaryOperator ctx.register :=
  negativeOperator (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch false refs.plus
      (reflectionBody (w := w) (width := width) within) d environment *
    nativeOperator (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch false
      (readWord refs.half) (flagBody (w := w) (width := width)) c environment *
    nativeOperator (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch false
      (readWord refs.half) (flagBody (w := w) (width := width)) b environment *
    nativeOperator (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch false
      (readWord refs.half) (lowBody (w := w) (width := width) within) a environment *
    negativeOperator (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch false refs.half
      (halfBody (w := w) (width := width) within) store environment

private def forwardProduct (environment : OracleModel.empty.Interpretation)
    (store : Store ctx) : UnitaryOperator ctx.register :=
  let stages := forwardStores (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch store
  forwardPhases (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch environment store
      stages.1 stages.2.1 stages.2.2.1 stages.2.2.2

private lemma forwardOperator_product (environment : OracleModel.empty.Interpretation) :
    (fun store : Store ctx => forwardOperator (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch store environment) =
      forwardProduct (w := w) (width := width) (ctx := ctx) (services := services)
        role within sameWires refs scratch environment := by
  funext store
  rfl

private lemma forwardStores_low_value (store : Store ctx)
    (positive : 0 < (store.read (readWord refs.half)).toNat)
    (scratchHalf : scratch.key ≠ refs.half.key) :
    ((forwardStores (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch store).1.read (readWord refs.half)).toNat =
        (store.read (readWord refs.half)).toNat := by
  exact negativeStore_restores (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch false refs.half
    (halfBody (w := w) (width := width) within) store positive scratchHalf

private lemma forwardStores_plus_value (separate : Constants.Separate refs)
    (store : Store ctx) (scratchPlus : scratch.key ≠ refs.plus.key) :
    ((forwardStores (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch store).2.2.2.read (readWord refs.plus)).toNat =
        (store.read (readWord refs.plus)).toNat := by
  let stages := forwardStores (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch store
  let a : Store ctx := stages.1
  let b : Store ctx := stages.2.1
  let c : Store ctx := stages.2.2.1
  have plusA := negativeStore_other_slot_value (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch
    false refs.half refs.plus (halfBody (w := w) (width := width) within) store
      (Ne.symm separate.plus_ne_half) scratchPlus
  have plusB := nativeStore_slot_value (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch false
    (readWord refs.half) (lowBody (w := w) (width := width) within) a refs.plus scratchPlus
  have plusC := nativeStore_slot_value (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch false
    (readWord refs.half) (flagBody (w := w) (width := width)) b refs.plus scratchPlus
  have plusD := nativeStore_slot_value (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch false
    (readWord refs.half) (flagBody (w := w) (width := width)) c refs.plus scratchPlus
  exact plusD.trans (plusC.trans (plusB.trans plusA))

private lemma forwardMatrices_word (halfValue : Nat)
    (reflectionPivot : Fin (2 ^ (width + 3) + 1))
    (environment : OracleModel.empty.Interpretation) :
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within
        (MAU.Addition.Gidney.biFlipGates (width + 3) reflectionPivot))).matrix environment *
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within
        [.x (MAU.Addition.Gidney.flagBit (width + 3))])).matrix environment *
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within
        [.x (MAU.Addition.Gidney.flagBit (width + 3))])).matrix environment *
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within
        (MAU.Addition.Gidney.lowOffsetGates (width + 3)
          (MAU.Addition.Gidney.pivotWord (width + 3) halfValue)))).matrix environment *
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within
        (MAU.Addition.Gidney.packedOffsetGates (width + 3)
          (MAU.Addition.Gidney.extendedNegatedPivot (width + 3) halfValue)))).matrix environment =
      forwardWordMatrix (w := w) (width := width) (ctx := ctx)
        role within sameWires halfValue reflectionPivot environment := by
  simp only [forwardWordMatrix, forwardWord, FoldPlacement.word_append,
    StoredWordInput.nativeAt_append_matrix, mul_assoc]

private lemma forwardMiddle_matrix (a b c : Store ctx) (halfValue : Nat)
    (lowRead : (a.read (readWord refs.half)).toNat = halfValue)
    (scratchHalf : scratch.key ≠ refs.half.key)
    (environment : OracleModel.empty.Interpretation) :
    nativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires scratch false (readWord refs.half)
      (flagBody (w := w) (width := width)) c environment *
    nativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires scratch false (readWord refs.half)
      (flagBody (w := w) (width := width)) b environment *
    nativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires scratch false (readWord refs.half)
      (lowBody (w := w) (width := width) within) a environment =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within
        [.x (MAU.Addition.Gidney.flagBit (width + 3))])).matrix environment *
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within
        [.x (MAU.Addition.Gidney.flagBit (width + 3))])).matrix environment *
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within
        (MAU.Addition.Gidney.lowOffsetGates (width + 3)
          (MAU.Addition.Gidney.pivotWord (width + 3) halfValue)))).matrix environment := by
  have halfSeparate : scratch.key ∉ (readWord refs.half).storageKeys := by
    simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using scratchHalf
  have lowMatrix := fold_low_operator_matrix (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires
    scratch false refs a halfValue lowRead halfSeparate environment
  have firstFlagMatrix := fold_flag_operator_matrix (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires
    scratch false (readWord refs.half) b halfSeparate environment
  have secondFlagMatrix := fold_flag_operator_matrix (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires
    scratch false (readWord refs.half) c halfSeparate environment
  have flags := congrArg₂ (fun x y : UnitaryOperator ctx.register => x * y)
    secondFlagMatrix firstFlagMatrix
  exact congrArg₂ (fun x y : UnitaryOperator ctx.register => x * y) flags lowMatrix

private lemma forwardPhases_matrix (store a b c d : Store ctx)
    (halfValue : Nat) (reflectionPivot : Fin (2 ^ (width + 3) + 1))
    (halfPositive : 0 < halfValue) (halfFits : halfValue < 2 ^ (width + 3))
    (plusPositive : 0 < reflectionPivot.val) (plusFits : reflectionPivot.val < 2 ^ (width + 3))
    (halfRead : (store.read (readWord refs.half)).toNat = halfValue)
    (lowRead : (a.read (readWord refs.half)).toNat = halfValue)
    (reflectionRead : (d.read (readWord refs.plus)).toNat = reflectionPivot.val)
    (scratchHalf : scratch.key ≠ refs.half.key) (scratchPlus : scratch.key ≠ refs.plus.key)
    (environment : OracleModel.empty.Interpretation) :
    forwardPhases (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch environment store a b c d =
      forwardWordMatrix (w := w) (width := width) (ctx := ctx)
        role within sameWires halfValue reflectionPivot environment := by
  have halfSeparate : scratch.key ∉ (readWord refs.half).storageKeys := by
    simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using scratchHalf
  have plusSeparate : scratch.key ∉ (readWord refs.plus).storageKeys := by
    simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using scratchPlus
  have halfMatrix := fold_half_operator_matrix (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires
    scratch false refs store halfValue halfPositive halfFits halfRead halfSeparate environment
  have reflectionMatrix := fold_reflection_operator_matrix (w := w) (width := width) (ctx := ctx)
    (services := services) role within
    sameWires scratch false refs d reflectionPivot plusPositive plusFits reflectionRead
    plusSeparate environment
  have middleMatrix := forwardMiddle_matrix (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch a b c halfValue lowRead
    scratchHalf environment
  exact measured_five_factor_matrix reflectionMatrix middleMatrix halfMatrix
    (forwardMatrices_word (w := w) (width := width) (ctx := ctx)
      role within sameWires halfValue reflectionPivot environment)

private lemma forwardProduct_matrix (separate : Constants.Separate refs) (store : Store ctx)
    (halfValue : Nat) (reflectionPivot : Fin (2 ^ (width + 3) + 1))
    (halfPositive : 0 < halfValue) (halfFits : halfValue < 2 ^ (width + 3))
    (plusPositive : 0 < reflectionPivot.val) (plusFits : reflectionPivot.val < 2 ^ (width + 3))
    (halfRead : (store.read (readWord refs.half)).toNat = halfValue)
    (plusRead : (store.read (readWord refs.plus)).toNat = reflectionPivot.val)
    (scratchHalf : scratch.key ≠ refs.half.key) (scratchPlus : scratch.key ≠ refs.plus.key)
    (environment : OracleModel.empty.Interpretation) :
    forwardProduct (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch environment store =
      forwardWordMatrix (w := w) (width := width) (ctx := ctx)
        role within sameWires halfValue reflectionPivot environment := by
  let stages := forwardStores (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch store
  let a : Store ctx := stages.1
  let b : Store ctx := stages.2.1
  let c : Store ctx := stages.2.2.1
  let d : Store ctx := stages.2.2.2
  have halfPositiveBefore : 0 < (store.read (readWord refs.half)).toNat := by
    rw [halfRead]
    exact halfPositive
  have lowRead : (a.read (readWord refs.half)).toNat = halfValue :=
    (forwardStores_low_value (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch store halfPositiveBefore scratchHalf).trans halfRead
  have reflectionRead : (d.read (readWord refs.plus)).toNat = reflectionPivot.val :=
    (forwardStores_plus_value (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch separate store scratchPlus).trans plusRead
  exact forwardPhases_matrix (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch store a b c d halfValue reflectionPivot
    halfPositive halfFits plusPositive plusFits halfRead lowRead reflectionRead
    scratchHalf scratchPlus environment

/-- Real intermediate reads give precisely the full original five-block native matrix. -/
lemma fold_forward_operator_matrix (separate : Constants.Separate refs) (store : Store ctx)
    (halfValue : Nat) (reflectionPivot : Fin (2 ^ (width + 3) + 1))
    (halfPositive : 0 < halfValue) (halfFits : halfValue < 2 ^ (width + 3))
    (plusPositive : 0 < reflectionPivot.val) (plusFits : reflectionPivot.val < 2 ^ (width + 3))
    (halfRead : (store.read (readWord refs.half)).toNat = halfValue)
    (plusRead : (store.read (readWord refs.plus)).toNat = reflectionPivot.val)
    (scratchHalf : scratch.key ≠ refs.half.key) (scratchPlus : scratch.key ≠ refs.plus.key)
    (environment : OracleModel.empty.Interpretation) :
    forwardOperator (services := services) role within sameWires refs scratch store environment =
      forwardWordMatrix (w := w) (width := width) (ctx := ctx)
        role within sameWires halfValue reflectionPivot environment := by
  exact (congrFun (forwardOperator_product (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch environment) store).trans
      (forwardProduct_matrix (w := w) (width := width) (ctx := ctx) (services := services)
        role within sameWires refs scratch separate store halfValue reflectionPivot
        halfPositive halfFits plusPositive plusFits halfRead plusRead scratchHalf scratchPlus
        environment)

end

end Inversion.Runtime.FoldCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
