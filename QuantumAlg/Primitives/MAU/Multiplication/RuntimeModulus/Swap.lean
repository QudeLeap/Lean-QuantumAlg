/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.RuntimeModulus.Frame

/-! # Paid complete-word swaps on the actual recursive multiplication frame -/

namespace QuantumAlg.MAU.Multiplication.RuntimeModulus

noncomputable section

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding
open QuantumAlg.MAU.Addition.TTK

namespace PairSwap

def gates (n : Nat) : List (GateSpec (QuantumAlg.MAU.Addition.TTK.encoding n)) :=
  EncodedBit.Word.swapGates ⟨leftBit n⟩ ⟨rightBit n⟩ (fun i => ttkLeftRight_disjoint n i i)

lemma gates_step (n : Nat) (state : Word n × Word n) :
    stepList (gates n) state = (state.2, state.1) := by
  apply Prod.ext
  · apply Nat.FixedWidth.word_eq_of_testBit_eq (width := n)
    intro i
    have read := EncodedBit.Word.swapStep_get_left ⟨leftBit n⟩ ⟨rightBit n⟩
      (fun j => ttkLeftRight_disjoint n j j) i
      (fun j different => ttkLeftLeft_disjoint n j i different)
      (fun j => (ttkLeftRight_disjoint n i j).symm)
      (fun j => ttkLeftRight_disjoint n j i)
      (fun j different => ttkRightRight_disjoint n j i different) state
    change (leftBit n i).get (stepList (gates n) state) = (rightBit n i).get state at read
    simpa only [ttkLeftBit_get, ttkRightBit_get] using read
  · apply Nat.FixedWidth.word_eq_of_testBit_eq (width := n)
    intro i
    have read := EncodedBit.Word.swapStep_get_right ⟨leftBit n⟩ ⟨rightBit n⟩
      (fun j => ttkLeftRight_disjoint n j j) i
      (fun j different => ttkLeftLeft_disjoint n j i different)
      (fun j => (ttkLeftRight_disjoint n i j).symm)
      (fun j => ttkLeftRight_disjoint n j i)
      (fun j different => ttkRightRight_disjoint n j i different) state
    change (rightBit n i).get (stepList (gates n) state) = (leftBit n i).get state at read
    simpa only [ttkLeftBit_get, ttkRightBit_get] using read

lemma counts (n : Nat) :
    ((gates n).map toffoliMultiplicity).sum = 0 ∧
      ((gates n).map cnotMultiplicity).sum = 3 * n ∧
      ((gates n).map xMultiplicity).sum = 0 := by
  have t := EncodedBit.Word.swapGates_toffoliMultiplicity_sum
    (⟨leftBit n⟩ : EncodedBit.Word (QuantumAlg.MAU.Addition.TTK.encoding n) n)
    ⟨rightBit n⟩ (fun i => ttkLeftRight_disjoint n i i)
  have c := EncodedBit.Word.swapGates_cnotMultiplicity_sum
    (⟨leftBit n⟩ : EncodedBit.Word (QuantumAlg.MAU.Addition.TTK.encoding n) n)
    ⟨rightBit n⟩ (fun i => ttkLeftRight_disjoint n i i)
  have size := EncodedBit.Word.swapGates_length
    (⟨leftBit n⟩ : EncodedBit.Word (QuantumAlg.MAU.Addition.TTK.encoding n) n)
    ⟨rightBit n⟩ (fun i => ttkLeftRight_disjoint n i i)
  have all := QuantumAlg.MAU.ModularAddition.RuntimeModulus.native_axis_sum (gates n)
  change ((gates n).map toffoliMultiplicity).sum = 0 at t
  change ((gates n).map cnotMultiplicity).sum = 3 * n at c
  change (gates n).length = 3 * n at size
  exact ⟨t, c, by omega⟩

end PairSwap

def swapSourceTarget (n count : Nat) : List (GateSpec (encoding n count)) :=
  rootGates n count (QuantumAlg.MAU.ModularAddition.RuntimeModulus.liftBase n (PairSwap.gates n))

lemma swapSourceTarget_step (n count : Nat) (state : Registers n count) :
    stepList (swapSourceTarget n count) state =
      modifyRoot n count
        (fun data => ((data.1.1, ((data.1.2.1.2, data.1.2.1.1), data.1.2.2)), data.2)) state := by
  rw [swapSourceTarget, rootGates_step]
  congr 1
  funext data
  rw [QuantumAlg.MAU.ModularAddition.RuntimeModulus.liftBase_step, PairSwap.gates_step]

def swapHistory (n count : Nat) : List (GateSpec (encoding n (count + 1))) :=
  ((PairSwap.gates n).map
    (GateSpec.prodLeft (.prod (targetSavedEncoding n count) ExternalWord.flags))).map
      (historyPlacement n count).placeGate

lemma swapHistory_step (n count : Nat) (state : Registers n (count + 1)) :
    stepList (swapHistory n count) state =
      (replaceTarget n count state.1 state.2.1,
        ((root n count state.1).1.2.1.2, state.2.2)) := by
  erw [swapHistory, FullPlacement.placeGates_step]
  unfold FullPlacement.step
  erw [stepList_prodLeft, PairSwap.gates_step]
  change ((targetPlacement n count).grouping.symm
      (state.2.1, ((targetPlacement n count).grouping state.1).2),
        (((targetPlacement n count).grouping state.1).1, state.2.2)) = _
  rw [targetPlacement_read, targetPlacement_replace]

end

end QuantumAlg.MAU.Multiplication.RuntimeModulus
