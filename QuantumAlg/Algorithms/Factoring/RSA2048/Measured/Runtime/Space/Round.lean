/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Space
import all QuantumAlg.Util.Classical.NumberTheory.Extended.Bounds

/-! # Actual measured-round classical scratch at the fixed RSA width -/

namespace QuantumAlg.Factoring.RSA2048.Measured.Runtime

open Execution
open ClassicalRoutines.NumberTheory.Checked.SignedReduction
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime

noncomputable section

private lemma signedWidth_le_quadratic (width : Nat) :
    signedWidth width ≤ (width + 1) * (2 * (width + 1) + 1) + 3 :=
  ClassicalAlgorithms.NumberTheory.XGCD.executionCoefficientWidth_le_quadratic (width + 1)

attribute [local irreducible] signedWidth

private def roundScratchBits (width coefficient : Nat) : Nat :=
  max
    (2 * width + 1 +
      max (8 * (width + 1) + 9 * coefficient + 1)
        (if width = 0 then 0 else 10 * width + 9 * coefficient + 10))
    (max ((2 * width + 4) * 1) (1 + (width + 1)))

private lemma roundScratchBits_mono (width : Nat) : Monotone (roundScratchBits width) := by
  intro left right bounded
  have common := Nat.mul_le_mul_left 9 bounded
  have producer : 8 * (width + 1) + 9 * left + 1 ≤ 8 * (width + 1) + 9 * right + 1 :=
    Nat.add_le_add_right (Nat.add_le_add_left common _) _
  have stage : (if width = 0 then 0 else 10 * width + 9 * left + 10) ≤
      if width = 0 then 0 else 10 * width + 9 * right + 10 := by
    by_cases zero : width = 0
    · simp [zero]
    · simpa [zero] using Nat.add_le_add_right (Nat.add_le_add_left common (10 * width)) 10
  exact max_le_max (Nat.add_le_add_left (max_le_max producer stage) _) le_rfl

private lemma roundScratch_classicalBits (width : Nat) :
    Member.Trial.roundScratch width .classicalBits =
      roundScratchBits width (signedWidth width) := by
  have binary : CShape.bitWidth (.finite 2) = 1 := by decide
  change max
    ((Inputs.privateSpace width : SpacePool .quantum) .classicalBits +
      max ((Inputs.scratchSpace width : SpacePool .quantum) .classicalBits)
        ((Stage.extraSpace width : SpacePool .quantum) .classicalBits))
    (max ((2 * width + 4) * CShape.bitWidth (.finite 2)) (1 + (width + 1))) =
      roundScratchBits width (signedWidth width)
  rw [Inputs.privateSpace_eq, Inputs.scratchSpace_eq,
    MAU.Multiplication.Gidney.Measured.Runtime.Prepared.producerSpace_eq_bits, binary]
  change max
    (2 * width + 1 + max (8 * (width + 1) + 9 * signedWidth width + 1)
      (if width = 0 then 0 else 10 * width + 9 * signedWidth width + 10))
    (max ((2 * width + 4) * 1) (1 + (width + 1))) =
      roundScratchBits width (signedWidth width)
  rfl

private lemma roundScratch_classicalBits_le_of_coefficient {width bound limit : Nat}
    (coefficient : signedWidth width ≤ bound) (arithmetic : roundScratchBits width bound ≤ limit) :
    Member.Trial.roundScratch width .classicalBits ≤ limit :=
  (roundScratch_classicalBits width).trans_le
    ((roundScratchBits_mono width coefficient).trans arithmetic)

/-- This arithmetic is independent of the 2,049-bit input and its runtime circuit. -/
private lemma roundScratch_fixed_arithmetic : roundScratchBits 2_048 8_398_854 ≤ 75_614_273 := by
  norm_num [roundScratchBits, Nat.max_def]

lemma roundScratch_classicalBits_le :
    Member.Trial.roundScratch 2_048 .classicalBits ≤ 75_614_273 := by
  have bounded : signedWidth 2_048 ≤ 8_398_854 :=
    (signedWidth_le_quadratic 2_048).trans_eq (by norm_num)
  exact roundScratch_classicalBits_le_of_coefficient (width := 2_048)
    (bound := 8_398_854) (limit := 75_614_273) bounded roundScratch_fixed_arithmetic

end

end QuantumAlg.Factoring.RSA2048.Measured.Runtime
