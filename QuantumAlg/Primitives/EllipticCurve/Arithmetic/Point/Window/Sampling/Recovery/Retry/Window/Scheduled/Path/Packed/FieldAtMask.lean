/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MeasuredColumnNormal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Packed.ActionField

/-! # The packed native field at the original unmodified measurement mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

private lemma native_field_at_original_mask {Original Native Value : Type}
    (code : Original = Native) (read : Native → Value)
    (original : Original) (decoded : Native)
    (same : cast code.symm decoded = original) :
    read decoded = read (cast code original) := by
  subst Native
  exact congrArg read same

private def packed_action_field_at_original_mask {Original Native Value : Type} {R : Register}
    (project : MeasuredActionProof R → Value)
    (code : Original = Native) (read : Native → Value)
    (original : Original) (decoded : Native)
    (sameMask : cast code.symm decoded = original)
    {packed measured : MeasuredActionProof R} (sameAction : packed = measured)
    (field : project measured = read decoded) :
    PLift (project packed = read (cast code original)) :=
  let inPacked := @transport_packed_action_field R Value project packed measured sameAction
    (read decoded) field
  let inOriginal := native_field_at_original_mask code read original decoded sameMask
  @PLift.up _ (inPacked.down.trans inOriginal)

private def packed_operator_at_original_mask {Original Native : Type} {R : Register}
    (code : Original = Native) (operator : Native → HilbertOperator R)
    (original : Original) (decoded : Native)
    (sameMask : cast code.symm decoded = original)
    {packed measured : MeasuredActionProof R} (sameAction : packed = measured)
    (sameOperator : measured.operator = operator decoded) :
    PLift (packed.operator = operator (cast code original)) :=
  @packed_action_field_at_original_mask Original Native (HilbertOperator R) R
    (@MeasuredActionProof.operator R) code operator original decoded sameMask packed measured
    sameAction sameOperator

private def packed_coefficient_at_original_mask {Original Native : Type} {R : Register}
    (code : Original = Native) (coefficient : Native → ℂ)
    (original : Original) (decoded : Native)
    (sameMask : cast code.symm decoded = original)
    {packed measured : MeasuredActionProof R} (sameAction : packed = measured)
    (sameCoefficient : measured.coefficient = coefficient decoded) :
    PLift (packed.coefficient = coefficient (cast code original)) :=
  @packed_action_field_at_original_mask Original Native ℂ R (@MeasuredActionProof.coefficient R)
    code coefficient original decoded sameMask packed measured sameAction sameCoefficient

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
