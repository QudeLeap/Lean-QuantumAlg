/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters
import all QuantumAlg.Primitives.MAU.Addition.TTK.Layout
import all QuantumAlg.Primitives.MAU.Addition.HRS.Carry
import all QuantumAlg.Components.Encoded.BitGates.WirePlacement.Subsystem.Gates
import Mathlib.Tactic.FinCases

/-!
# Two native quantum words and a reduction flag
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition

noncomputable section

open QuantumAlg QuantumAlg.EncodedBit GateSpec

abbrev Registers (params : Parameters) := MAU.Addition.TTK.OverflowRegisters (width params)

abbrev encoding (params : Parameters) : BinaryLabelEncoding (Registers params) :=
    MAU.Addition.TTK.overflowEncoding (width params)

def addendBit (params : Parameters) (index : Fin (width params)) : EncodedBit (encoding params) :=
  MAU.Addition.TTK.withOverflowBit (MAU.Addition.TTK.leftBit (width params) index)

def targetBit (params : Parameters) (index : Fin (width params)) : EncodedBit (encoding params) :=
  MAU.Addition.TTK.withOverflowBit (MAU.Addition.TTK.rightBit (width params) index)

def reductionBit (params : Parameters) : EncodedBit (encoding params) :=
    MAU.Addition.TTK.overflowBit (width params)

private lemma product_onto {Left Right : Type}
    (left : BinaryLabelEncoding Left) (right : BinaryLabelEncoding Right)
    (leftOnto : Function.Surjective left.encode) (rightOnto : Function.Surjective right.encode) :
    Function.Surjective (BinaryLabelEncoding.prod left right).encode := by
  intro label
  obtain ⟨⟨leftLabel, rightLabel⟩, rfl⟩ :=
    (prodEquiv (m := left.width) (n := right.width)).surjective label
  obtain ⟨leftState, rfl⟩ := leftOnto leftLabel
  obtain ⟨rightState, rfl⟩ := rightOnto rightLabel
  exact ⟨(leftState, rightState), rfl⟩

private lemma bool_onto : Function.Surjective BinaryLabelEncoding.bool.encode := by
  intro flag
  fin_cases flag
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private lemma overflow_onto (wordWidth : Nat) :
    Function.Surjective (MAU.Addition.TTK.overflowEncoding wordWidth).encode :=
  product_onto (MAU.Addition.TTK.encoding wordWidth) BinaryLabelEncoding.bool
    (product_onto (BinaryLabelEncoding.finIdentity wordWidth)
      (BinaryLabelEncoding.finIdentity wordWidth)
      Function.surjective_id Function.surjective_id) bool_onto

private lemma carry_onto (wordWidth : Nat) :
    Function.Surjective (MAU.Addition.HRS.carryEncoding wordWidth).encode :=
  product_onto (BinaryLabelEncoding.finIdentity wordWidth)
    (BinaryLabelEncoding.finIdentity (wordWidth - 2 + 1))
    Function.surjective_id Function.surjective_id

lemma encoding_onto (params : Parameters) : Function.Surjective (encoding params).encode :=
    overflow_onto (width params)
lemma carryEncoding_onto (params : Parameters) : Function.Surjective
    (MAU.Addition.HRS.carryEncoding (width params)).encode := carry_onto (width params)

/-- HRS input is the target word, output is the existing flag, and dirty work is existing addend. -/
def carryPosition (params : Parameters) (index : Fin (MAU.Addition.HRS.carryEncoding (width
    params)).width) :
    Fin (encoding params).width :=
  ⟨if index.val < (width params) then (width params) + index.val
    else if index.val = (width params) then (width params) + (width params) else index.val -
      (width params) - 1, by
      have bounded := index.isLt
      change index.val < (width params) + ((width params) - 2 + 1) at bounded
      change (if index.val < (width params) then (width params) + index.val
        else if index.val = (width params) then (width params) + (width params) else index.val -
          (width params) - 1) <
          (width params) + (width params) + 1
      have widthAtLeastTwo : 2 ≤ (width params) := (atLeastTwo params)
      by_cases input : index.val < (width params)
      · rw [ite_eq_left input]
        omega
      · rw [ite_eq_right input]
        by_cases output : index.val = (width params)
        · rw [ite_eq_left output]
          omega
        · rw [ite_eq_right output]
          omega⟩

lemma carryPosition_injective (params : Parameters) : Function.Injective (carryPosition params) :=
    by
  intro left right same
  have positions := congrArg Fin.val same
  have leftBound := left.isLt
  have rightBound := right.isLt
  change left.val < (width params) + ((width params) - 2 + 1) at leftBound
  change right.val < (width params) + ((width params) - 2 + 1) at rightBound
  apply Fin.ext
  change (if left.val < (width params) then (width params) + left.val
    else if left.val = (width params) then (width params) + (width params) else left.val - (width
      params) - 1) =
      (if right.val < (width params) then (width params) + right.val
        else if right.val = (width params) then (width params) + (width params) else right.val -
          (width params) - 1) at positions
  have widthAtLeastTwo : 2 ≤ (width params) := (atLeastTwo params)
  split_ifs at positions <;> omega

def carrySubsystem (params : Parameters) : WireSubsystem (MAU.Addition.HRS.carryEncoding (width
    params)) (encoding params) where
  wires := ⟨(carryPosition params), (carryPosition_injective params)⟩

/-- The complement is the exact existing two-bit remainder of the preserved addend. -/
lemma interface_width (params : Parameters) : (encoding params).width = 2 * (width params) + 1 := by
  change (width params) + (width params) + 1 = 2 * (width params) + 1; omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition
