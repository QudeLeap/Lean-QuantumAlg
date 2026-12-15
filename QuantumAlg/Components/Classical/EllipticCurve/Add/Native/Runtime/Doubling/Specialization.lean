/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Doubling.Values
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Doubling.Semantics

/-!
# Fixed-curve doubling values as a stored-parameter specialization

Loading a word's natural representative returns the same finite word.
With the curve coefficient encoding, the stored-parameter doubling values
therefore equal the fixed-curve values for every finite point input.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution

noncomputable section

variable {width : Nat}

private lemma wordOfNat_readback (word : CShape.Word width) :
    CShape.wordOfNat width word.toNat = word := by
  cases word with
  | unsignedWord value =>
      exact congrArg CShape.Value.unsignedWord
        (Fin.ext (Nat.mod_eq_of_lt value.isLt))

/-- The six doubling values specialize to the fixed-curve coefficient encoding. -/
lemma doublingValues_eq_original (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (x y : CShape.Word width) :
    doublingValues curve.field (Add.Native.doublingCurveAWord curve) x y =
      Add.Native.doublingValues curve x y := by
  dsimp only [doublingValues, Add.Native.doublingValues]
  rw [wordOfNat_readback]

/-- Stored-parameter doubling gives the full fixed-curve value for every finite point. -/
lemma doublingOutputValue_eq_original
    (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (point : CShape.Value (PointEquality.RawPointShape width)) :
    doublingOutputValue curve.field (Add.Native.doublingCurveAWord curve) point =
      Add.Native.doublingOutputValue curve point := by
  dsimp only [doublingOutputValue, Add.Native.doublingOutputValue]
  simp only [doublingValues_eq_original]

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
