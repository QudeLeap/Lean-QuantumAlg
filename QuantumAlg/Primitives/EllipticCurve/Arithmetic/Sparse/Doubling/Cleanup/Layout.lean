/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Even.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Carry

/-! # Original-wire comparison layout for the nondegenerate parameterized doubling case -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling.Cleanup

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

/-- Internal layout premises, derived on the nondegenerate odd-modulus branch. -/
structure Certificate (params : Parameters) : Prop where
  widthEnough : 3 ≤ width params
  complementEnough : 2 ≤ complement params

lemma certificate_of_nondegenerate (params : Parameters) (odd : modulus params % 2 = 1)
    (nontrivial : 1 < modulus params) (notOne : complement params ≠ 1) : Certificate params := by
  have positive : 0 < complement params := params.complementPositive
  exact
    { widthEnough := cleanup_width params odd nontrivial notOne
      complementEnough := by omega }

abbrev highWidth (params : Parameters) : Nat := width params - 1

private lemma high_enough (params : Parameters) (certificate : Certificate params) :
    2 ≤ highWidth params := by
  have enough := certificate.widthEnough
  change 2 ≤ width params - 1
  omega

private lemma widths (params : Parameters) : width params = highWidth params + 1 := by
  have enough := atLeastTwo params
  change width params = width params - 1 + 1
  omega

private lemma capacity_half (params : Parameters) : capacity params = 2 ^ highWidth params * 2 :=
  (congrArg (fun exponent : Nat => 2 ^ exponent) (widths params)).trans (Nat.pow_succ _ _)

private lemma complement_half_bound (params : Parameters) :
    complement params / 2 < 2 ^ highWidth params := by
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
  exact (complement_lt_capacity params).trans_eq (capacity_half params)

private lemma high_onto (params : Parameters) :
    Function.Surjective (MAU.Addition.HRS.carryEncoding (highWidth params)).encode :=
  ModularAddition.carry_onto (highWidth params)

/-- Its overflow compares the high word with half the actual odd complement. -/
def comparisonConstant (params : Parameters) (certificate : Certificate params) :
    Fin (2 ^ highWidth params) :=
  ⟨2 ^ highWidth params - complement params / 2,
    Nat.sub_lt (Nat.two_pow_pos _) (Nat.div_pos certificate.complementEnough (by decide))⟩

def comparisonPosition (params : Parameters) (certificate : Certificate params)
    (index : Fin (MAU.Addition.HRS.carryEncoding (highWidth params)).width) :
    Fin (encoding params).width :=
  ⟨if index.val < highWidth params then width params + index.val
    else if index.val = highWidth params then width params + width params
    else index.val - highWidth params - 1, by
      have bounded := index.isLt
      change index.val < highWidth params + (highWidth params - 2 + 1) at bounded
      change (if index.val < highWidth params then width params + index.val
        else if index.val = highWidth params then width params + width params
        else index.val - highWidth params - 1) < width params + width params + 1
      have same := widths params
      have enough := high_enough params certificate
      split_ifs <;> omega⟩

lemma comparisonPosition_injective (params : Parameters) (certificate : Certificate params) :
    Function.Injective (comparisonPosition params certificate) := by
  intro left right same
  have positions := congrArg Fin.val same
  have leftBound := left.isLt
  have rightBound := right.isLt
  change left.val < highWidth params + (highWidth params - 2 + 1) at leftBound
  change right.val < highWidth params + (highWidth params - 2 + 1) at rightBound
  apply Fin.ext
  dsimp only [comparisonPosition] at positions
  have relation := widths params
  have enough := high_enough params certificate
  split_ifs at positions <;> omega

def comparisonSubsystem (params : Parameters) (certificate : Certificate params) :
    WireSubsystem (MAU.Addition.HRS.carryEncoding (highWidth params)) (encoding params) where
  wires :=
    ⟨comparisonPosition params certificate, comparisonPosition_injective params certificate⟩

/-- A distinct existing source bit, with arbitrary incoming value, supplies dirty control work. -/
def controlWork (params : Parameters) (certificate : Certificate params) :
    EncodedBit (encoding params) := addendBit params ⟨2, certificate.widthEnough⟩

lemma low_outside (params : Parameters) (certificate : Certificate params) :
    (targetLow params).wire ∉ Set.range (comparisonSubsystem params certificate).wires := by
  rintro ⟨source, same⟩
  have location := congrArg Fin.val same
  have bounded := source.isLt
  change source.val < highWidth params + (highWidth params - 2 + 1) at bounded
  change (if source.val < highWidth params then width params + source.val
    else if source.val = highWidth params then width params + width params
    else source.val - highWidth params - 1) =
      width params + (width params - 1 - 0) at location
  have relation := widths params
  have enough := high_enough params certificate
  split_ifs at location <;> omega

lemma work_outside (params : Parameters) (certificate : Certificate params) :
    (controlWork params certificate).wire ∉
      Set.range (comparisonSubsystem params certificate).wires := by
  rintro ⟨source, same⟩
  have location := congrArg Fin.val same
  have bounded := source.isLt
  change source.val < highWidth params + (highWidth params - 2 + 1) at bounded
  change (if source.val < highWidth params then width params + source.val
    else if source.val = highWidth params then width params + width params
    else source.val - highWidth params - 1) = width params - 1 - 2 at location
  have relation := widths params
  have enough := high_enough params certificate
  split_ifs at location <;> omega

lemma low_work_ne (params : Parameters) (certificate : Certificate params) :
    (targetLow params).wire ≠ (controlWork params certificate).wire := by
  intro same
  have positions := congrArg Fin.val same
  change width params + (width params - 1) = width params - 1 - 2 at positions
  have enough := certificate.widthEnough
  omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling.Cleanup
