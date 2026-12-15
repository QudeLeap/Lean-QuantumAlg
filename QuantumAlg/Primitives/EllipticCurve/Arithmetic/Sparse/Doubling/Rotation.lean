/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Layout
import all QuantumAlg.Components.Encoded.BitGates.Word.CyclicShift

/-!
# Native target rotation on the parameterized original arithmetic frame

The literal adjacent-CNOT sweep retains the complete quantum source word and
incoming flag. No work bit is initialized, measured, or discarded.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

private lemma adjacent_rotation_readout {Data : Type} {binary : BinaryLabelEncoding Data}
    {size : Nat} (word : EncodedBit.Word binary size)
    (separate : ∀ left right : Fin size, left ≠ right →
      (word.bit left).wire ≠ (word.bit right).wire)
    (large : 2 ≤ size) (readout : Data → BitVec size)
    (read : ∀ index state, (word.bit index).get state = (readout state).getMsbD index.val)
    (state : Data) :
    readout (word.adjacentShiftLeftStep separate state) = (readout state).rotateLeft 1 := by
  let : NeZero size := ⟨by omega⟩
  apply BitVec.eq_of_getMsbD_eq
  intro index within
  have entry := EncodedBit.Word.adjacentShiftLeftStep_get_indexPerm
    word separate ⟨index, within⟩ state
  rw [EncodedBit.Word.adjacentSwapIndexPerm_ofFn_eq_finRotate, read, read] at entry
  have position : (finRotate size ⟨index, within⟩).val = (1 + index) % size := by
    rw [finRotate_apply, Fin.val_add]
    have one : (1 : Fin size).val = 1 := by
      change 1 % size = 1
      exact Nat.mod_eq_of_lt (by omega)
    change (index + (1 : Fin size).val) % size = _
    rw [one, Nat.add_comm index 1]
  rw [position] at entry
  simpa only [BitVec.getMsbD_rotateLeft, within, decide_true, Bool.true_and] using entry

local instance (params : Parameters) : NeZero (width params) :=
  ⟨by have positive := atLeastTwo params; omega⟩

private def reversedIndex (params : Parameters) (index : Fin (width params)) :
    Fin (width params) :=
  ⟨width params - 1 - index.val, by have bounded := index.isLt; omega⟩

/-- The original target in physical most-significant-first order. -/
def targetWord (params : Parameters) : EncodedBit.Word (encoding params) (width params) :=
  ⟨fun index => targetBit params (reversedIndex params index)⟩

private lemma targetWord_distinct (params : Parameters) (left right : Fin (width params))
    (different : left ≠ right) :
    ((targetWord params).bit left).wire ≠ ((targetWord params).bit right).wire := by
  apply MAU.Addition.TTK.ttkWithOverflowBit_disjoint
  apply MAU.Addition.TTK.ttkRightRight_disjoint
  intro same
  apply different
  apply Fin.ext
  have positions := congrArg Fin.val same
  have leftBound := left.isLt
  have rightBound := right.isLt
  dsimp only [reversedIndex] at positions
  omega

private lemma targetWord_get (params : Parameters) (index : Fin (width params))
    (state : Registers params) :
    ((targetWord params).bit index).get state =
      (BitVec.ofFin (w := width params) state.1.2).getMsbD index.val := by
  simp only [targetWord, targetBit, MAU.Addition.TTK.ttkWithOverflowBit_get,
    MAU.Addition.TTK.ttkRightBit_get, reversedIndex,
    BitVec.getMsbD_eq_getLsbD, index.isLt, decide_true, Bool.true_and, BitVec.getLsbD]
  rfl

/-- One actual cyclic target rotation using only existing-wire CNOTs. -/
def rotationGates (params : Parameters) : List (GateSpec (encoding params)) :=
  EncodedBit.Word.adjacentShiftLeftGates (targetWord params) (targetWord_distinct params)

/-- Every restoration instruction remains in the exact native inverse. -/
def inverseRotationGates (params : Parameters) : List (GateSpec (encoding params)) :=
  (rotationGates params).reverse

def rotationProgram (params : Parameters) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (encoding params).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (rotationGates params)

private def withoutTarget (params : Parameters) (state : Registers params) : Registers params :=
  ((state.1.1, 0), state.2)

private lemma withoutTarget_cnot (params : Parameters) (left right : Fin (width params))
    (state : Registers params) :
    withoutTarget params
      (cnotStep ((targetWord params).bit left) ((targetWord params).bit right) state) =
      withoutTarget params state := by
  unfold cnotStep
  split <;> rfl

private lemma withoutTarget_swap (params : Parameters) (index : Fin (width params - 1))
    (state : Registers params) :
    withoutTarget params (stepList
      (EncodedBit.Word.adjacentSwapGates (targetWord params) (targetWord_distinct params) index)
      state) = withoutTarget params state := by
  simp only [EncodedBit.Word.adjacentSwapGates, swapGates, stepList, step,
    id_eq, withoutTarget_cnot]

private lemma withoutTarget_indices (params : Parameters)
    (indices : List (Fin (width params - 1))) (state : Registers params) :
    withoutTarget params (stepList
      (indices.flatMap
        (EncodedBit.Word.adjacentSwapGates (targetWord params) (targetWord_distinct params)))
      state) = withoutTarget params state := by
  induction indices generalizing state with
  | nil => rfl
  | cons index rest ih =>
      rw [List.flatMap_cons, stepList_append, ih, withoutTarget_swap]

private lemma rotation_complement (params : Parameters) (state : Registers params) :
    withoutTarget params (stepList (rotationGates params) state) =
      withoutTarget params state :=
  withoutTarget_indices params (List.ofFn fun index : Fin (width params - 1) => index) state

private lemma rotation_source (params : Parameters) (first second : Registers params)
    (same : withoutTarget params first = withoutTarget params second) :
    first.1.1 = second.1.1 := by
  have projected : (withoutTarget params first).1.1 = (withoutTarget params second).1.1 :=
    congrArg (fun state : Registers params => state.1.1) same
  exact projected

private lemma rotation_flag (params : Parameters) (first second : Registers params)
    (same : withoutTarget params first = withoutTarget params second) : first.2 = second.2 := by
  have projected : (withoutTarget params first).2 = (withoutTarget params second).2 :=
    congrArg (fun state : Registers params => state.2) same
  exact projected

private lemma rotation_coordinates_eq {First Second Third : Type}
    {first second : (First × Second) × Third}
    (left : first.1.1 = second.1.1) (right : first.1.2 = second.1.2)
    (flag : first.2 = second.2) : first = second :=
  Prod.ext (Prod.ext left right) flag

private lemma readout_fin_eq {size : Nat} (first : Fin (2 ^ size)) (second : BitVec size)
    (same : BitVec.ofFin first = second) : first = second.toFin :=
  congrArg BitVec.toFin same

private lemma rotation_step_function (params : Parameters) :
    stepList (rotationGates params) =
      (targetWord params).adjacentShiftLeftStep (targetWord_distinct params) := by
  unfold rotationGates EncodedBit.Word.adjacentShiftLeftStep
  rfl

section

-- Preserve the existing proof boundary: use native-list laws without evaluating the sweep.
attribute [local irreducible] GateSpec.stepList

private lemma rotation_target (params : Parameters) (state : Registers params) :
    BitVec.ofFin (w := width params) (stepList (rotationGates params) state).1.2 =
      (BitVec.ofFin (w := width params) state.1.2).rotateLeft 1 := by
  have native : BitVec.ofFin (w := width params) (stepList (rotationGates params) state).1.2 =
      BitVec.ofFin (w := width params)
        ((targetWord params).adjacentShiftLeftStep (targetWord_distinct params) state).1.2 :=
    congrArg (fun action : Registers params → Registers params =>
      BitVec.ofFin (w := width params) (action state).1.2) (rotation_step_function params)
  exact native.trans (adjacent_rotation_readout (targetWord params) (targetWord_distinct params)
    (atLeastTwo params) (fun value : Registers params => BitVec.ofFin (w := width params) value.1.2)
    (targetWord_get params) state)

/-- Exact action on the full quantum frame, including arbitrary source words and flags. -/
lemma rotationGates_step (params : Parameters) (state : Registers params) :
    stepList (rotationGates params) state =
      ((state.1.1, ((BitVec.ofFin (w := width params) state.1.2).rotateLeft 1).toFin),
        state.2) := by
  have retained := rotation_complement params state
  have target := rotation_target params state
  have source : (stepList (rotationGates params) state).1.1 = state.1.1 :=
    rotation_source params _ _ retained
  have flag : (stepList (rotationGates params) state).2 = state.2 :=
    rotation_flag params _ _ retained
  have targetFin : (stepList (rotationGates params) state).1.2 =
      ((BitVec.ofFin (w := width params) state.1.2).rotateLeft 1).toFin :=
    readout_fin_eq _ _ target
  exact rotation_coordinates_eq source targetFin flag

end

/-- The complete reversed list restores the original physical frame. -/
lemma inverseRotation_rotation (params : Parameters) (state : Registers params) :
    stepList (inverseRotationGates params) (stepList (rotationGates params) state) = state :=
  stepList_reverse_stepList (rotationGates params) state

/-- The native realization retains phases and therefore arbitrary external references. -/
lemma rotation_realizes (params : Parameters)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding params) (rotationProgram params) environment
      (fun state =>
        ((state.1.1, ((BitVec.ofFin (w := width params) state.1.2).rotateLeft 1).toFin),
          state.2)) :=
  realizesList_congrStep (QubitLayout.canonical _) .empty (rotationGates params)
    (rotationGates_step params) environment

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
