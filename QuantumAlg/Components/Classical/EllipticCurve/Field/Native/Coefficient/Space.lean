/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Coefficient.Resources
import all QuantumAlg.Util.Classical.NumberTheory.Extended.Bounds

/-!
# Classical storage of field-coefficient computation

The four persistent words coexist with the larger active arithmetic scope.
The exact count retains the actual extended-Euclidean coefficient width. Its
proved quadratic ceiling bounds storage without enumerating finite inputs.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native

open ClassicalAlgorithms.NumberTheory.XGCD
open NumberTheory.XGCD.Native NumberTheory.Checked.SignedReduction
open NumberTheory.Checked.SignedReduction.Native Modular.Reduce.Native

attribute [local irreducible] executionCoefficientWidth

/-- Persistent coefficient words and the maximum simultaneous arithmetic workspace. -/
def coefficientWorkspace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  ((coefficientShapes width).map SpacePool.ofShape).sum + coefficientActiveSpace kind width

/-- The persistent coefficient words coexist with the larger sequential arithmetic scope. -/
lemma coefficientWorkspace_classicalBits (kind : ProblemKind) (width : Nat) :
    coefficientWorkspace kind width .classicalBits =
      9 * executionCoefficientWidth (width + 1) + 8 * width + 9 := by
  have smaller : max (executionCoefficientWidth (width + 1)) (width + 1 + (width + 1)) ≤
      6 * executionCoefficientWidth (width + 1) + 4 * width + 5 :=
    max_le (by omega) (by omega)
  have dominated :
      max (executionCoefficientWidth (width + 1)) (width + 1 + (width + 1)) +
          (width + 1) + width + 1 + executionCoefficientWidth (width + 1) ≤
        width + 1 + (5 * (width + 1) + 7 * executionCoefficientWidth (width + 1) + 1) := by
    omega
  suffices reduced : executionCoefficientWidth (width + 1) +
      (executionCoefficientWidth (width + 1) + (width + 1 + (width + 1))) +
        Nat.max (width + 1 + (5 * (width + 1) + 7 * executionCoefficientWidth (width + 1) + 1))
          (max (executionCoefficientWidth (width + 1)) (width + 1 + (width + 1)) +
            (width + 1) + width + 1 + executionCoefficientWidth (width + 1)) =
              9 * executionCoefficientWidth (width + 1) + 8 * width + 9 by
    simpa [coefficientWorkspace, coefficientShapes,
      coefficientActiveSpace, signedReductionSpaceLimit,
      signedReductionScratchSpace, signedReductionArithmeticSpace,
      negativeCorrectionScratchSpace, divisionShape, SpacePool.ofShape, SpacePool.max,
      xgcdNativeRawScratch_classicalBits, signedWidth, xgcdWidth,
      NumberTheory.XGCD.PureXGCD.executionCoefficientWidth] using reduced
  rw [Nat.max_eq_max, Nat.max_eq_left dominated]
  omega

/-- The complete coefficient workspace has a quadratic bound at every input width. -/
lemma coefficientWorkspace_classicalBits_le_quadratic (kind : ProblemKind) (width : Nat) :
    coefficientWorkspace kind width .classicalBits ≤
      9 * ((width + 1) * (2 * (width + 1) + 1) + 3) + 8 * width + 9 := by
  rw [coefficientWorkspace_classicalBits]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left 9 (executionCoefficientWidth_le_quadratic (width + 1)))
    (8 * width)) 9

end QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native
