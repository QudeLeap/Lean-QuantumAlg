/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Opening
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Inverse
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.ClassicalPool.Literal

/-! # Literal paid coordinates of both streams and their actual retained member output -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open ShortDLP.CompiledMAU.Recycling.Measured.Runtime
open MAU.Multiplication.Gidney.Measured.Runtime
open ClassicalRoutines.Modular
open ClassicalRoutines.NumberTheory

noncomputable section

private def literalRow (width : Nat) : ResourcePool Model :=
  let load : ResourcePool Model := ResourcePool.scale width
    (ResourcePool.singleton (model := Model) (literalClassicalEvent (.wordUnary .shiftLeft width)) +
      ResourcePool.singleton (model := Model) (literalClassicalEvent (.wordUnary .increment width)))
  let reduction : ResourcePool Model := ResourcePool.ofCounts (model := Model)
    [(literalClassicalEvent (.wordBinary .sub width), 6),
      (literalClassicalEvent (.wordBinary .equal width), 3)]
  (load + literalMultiply width) +
    (ResourcePool.singleton (model := Model)
      (literalClassicalEvent (.wordResize (width + 1) width)) + reduction)

private def literalNegativePrefix (width : Nat) : ResourcePool Model :=
  ResourcePool.ofCounts (model := Model)
    [(literalClassicalEvent (.wordResize width (width + 1)), 1),
      (literalClassicalEvent (.wordBinary .remainder (width + 1)), 2),
      (literalClassicalEvent (.wordBinary .sub (width + 1)), 1),
      (literalClassicalEvent (.wordResize (width + 1) width), 1)]

private def literalPrepared (width : Nat) : ResourcePool Model :=
  let rows : ResourcePool Model := ResourcePool.scale width (literalRow width)
  literalCheckedInverse width + (rows + (literalNegativePrefix width + rows))

private lemma prepared_eq_literal (width : Nat) :
    Prepared.preparedClassicalBudget (oracles := .empty) (services := .empty) (width + 1) =
      literalPrepared (width + 1) := by
  unfold Prepared.preparedClassicalBudget literalPrepared Clean.cleanClassicalBudget
    Negative.negativeClassicalBudget
  change Checked.Native.Shared.checkedInverseEnvelope Model (width + 1) +
    ((width + 1) • Row.rowClassicalBudget (width + 1) +
      (Negative.negativePrefixBudget (width + 1) +
        (width + 1) • Row.rowClassicalBudget (width + 1))) = _
  rw [checkedInverse_eq_literal]
  all_goals rfl

private def literalSuffix (width bits : Nat) : ResourcePool Model :=
  ResourcePool.scale bits
    (ResourcePool.singleton (model := Model) (literalClassicalEvent (.wordUnary .copy width)) +
      literalPrepared width) +
    ResourcePool.scale (Nat.choose bits 2) (literalMultiply width)

private lemma suffix_eq_literal (width bits : Nat) :
    Stream.suffixClassicalBudget (width + 1) bits bits 0 = literalSuffix (width + 1) bits := by
  rw [Stream.suffixClassicalBudget_eq_closed (complete := Nat.zero_add bits), prepared_eq_literal]
  rfl

private def literalInversePreparation (width : Nat) : ResourcePool Model :=
  ResourcePool.ofList (model := Model)
    [literalClassicalEvent (.divRem width (width + 1)),
      literalClassicalEvent (.wordResize (width + 1) width)] +
    literalCheckedInverse width

private lemma memberInverse_eq_literal (width : Nat) :
    Member.inversePreparationBudget width = literalInversePreparation width := by
  unfold Member.inversePreparationBudget literalInversePreparation
  rw [checkedInverse_eq_literal]
  rfl

/-- One member includes both exponent streams, independent inverse, packing and actual reload. -/
def literalMemberClassical (m ell width : Nat) : ResourcePool Model :=
  let first := ell + m
  let measured := first + ell
  let program : ResourcePool Model := literalSuffix width first +
    (literalInversePreparation width + literalSuffix width ell)
  (program + ResourcePool.singleton (model := Model)
    (literalClassicalEvent (.nominalEncoding (.packFiniteBits measured)))) +
    literalPreparationClassical width

lemma memberClassical_eq_literal (m ell width : Nat) (positive : 0 < width) :
    Member.Trial.roundClassicalBudget m ell width = literalMemberClassical m ell width := by
  cases width with
  | zero => exact False.elim (Nat.not_lt_zero _ positive)
  | succ width =>
      unfold Member.Trial.roundClassicalBudget Member.programClassicalBudget literalMemberClassical
      rw [suffix_eq_literal, suffix_eq_literal, memberInverse_eq_literal]
      rfl

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
