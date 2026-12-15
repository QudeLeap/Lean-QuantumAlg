/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Tables
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Coefficient.Space
import all QuantumAlg.Util.Classical.NumberTheory.Extended.ExactWidth

/-!
# Exact native storage components of the actual table lifetimes

The persistent ten-cell frame and five per-window arrays are read directly
from their real allocated shapes. The original coefficient routine retains
its true widened execution width and larger sequential scratch scope. The
attained coefficient maximum gives a linear formula for the same storage.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer

open ClassicalAlgorithms.NumberTheory.XGCD
open NumberTheory.XGCD.Native NumberTheory.Checked.SignedReduction
open NumberTheory.Checked.SignedReduction.Native Modular.Reduce.Native

attribute [local irreducible] executionCoefficientWidth

/-- Storage of the actual four-word/constants/two-small-array package. -/
def sharedSpace (kind : ProblemKind) (width rowCount : Nat) : SpacePool kind :=
  ((sharedShapes width rowCount).map SpacePool.ofShape).sum

/-- Storage of the five actual complete arrays simultaneously live in one window. -/
def tableSpace (kind : ProblemKind) (width length : Nat) : SpacePool kind :=
  ((tableShapes width length).map SpacePool.ofShape).sum

/-- The original coefficient cells coexist with the maximum actual sequential arithmetic scope. -/
def coefficientScratchSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  ((Field.Native.coefficientShapes width).map SpacePool.ofShape).sum +
    Field.Native.coefficientActiveSpace kind width

/-- Both actual coordinate arrays and all eight scalar cells are fully charged. -/
lemma sharedSpace_classicalBits (kind : ProblemKind) (width rowCount : Nat) :
    sharedSpace kind width rowCount .classicalBits = (8 + 2 * rowCount) * width + 1 := by
  simp [sharedSpace, sharedShapes, SpacePool.ofShape, Nat.add_mul, Nat.mul_assoc]
  omega

/-- Every original row and every bit of all five physical arrays is included. -/
lemma tableSpace_classicalBits (kind : ProblemKind) (width length : Nat) :
    tableSpace kind width length .classicalBits = 5 * length * width := by
  simp [tableSpace, tableShapes, SpacePool.ofShape, Nat.mul_assoc]
  omega

/-- The existing widened coefficient engine keeps its original physical scratch formula. -/
lemma coefficientScratchSpace_classicalBits (kind : ProblemKind) (width : Nat) :
    coefficientScratchSpace kind width .classicalBits =
      9 * executionCoefficientWidth (width + 1) + 8 * width + 9 :=
  Field.Native.coefficientWorkspace_classicalBits kind width

/-- The true coefficient storage has a quadratic bound at every input width. -/
lemma coefficientScratchSpace_classicalBits_le_quadratic (kind : ProblemKind) (width : Nat) :
    coefficientScratchSpace kind width .classicalBits ≤
      9 * ((width + 1) * (2 * (width + 1) + 1) + 3) + 8 * width + 9 :=
  Field.Native.coefficientWorkspace_classicalBits_le_quadratic kind width

/-- The native engine runs on one extra input bit and two coefficient guard bits. -/
lemma coefficientScratchSpace_classicalBits_eq (kind : ProblemKind) (width : Nat) :
    coefficientScratchSpace kind width .classicalBits = 17 * width + 36 := by
  rw [coefficientScratchSpace_classicalBits, executionCoefficientWidth_eq]
  omega

/-- At width 256 the coefficient cells use exactly 259 bits each. -/
lemma coefficientScratchSpace256_classicalBits (kind : ProblemKind) :
    coefficientScratchSpace kind 256 .classicalBits = 4388 :=
  coefficientScratchSpace_classicalBits_eq kind 256

/-- Compatibility with the earlier quadratic estimate. -/
lemma coefficientScratchSpace256_classicalBits_le (kind : ProblemKind) :
    coefficientScratchSpace kind 256 .classicalBits ≤ 1193279 :=
  (coefficientScratchSpace256_classicalBits kind).le.trans (by decide)

private lemma shapeList_quantum (shapes : List CShape) (dimension : ℕ+) :
    ((shapes.map (SpacePool.ofShape (kind := .quantum))).sum)
      (.quantumSystems dimension) = 0 := by
  induction shapes with
  | nil => rfl
  | cons head rest ih =>
      simpa only [List.map_cons, List.sum_cons, Pi.add_apply, SpacePool.ofShape,
        Nat.zero_add] using ih

/-- All coefficient scratch cells are classical at every execution width. -/
lemma coefficientScratchSpace_quantumSystems (width : Nat) (dimension : ℕ+) :
    coefficientScratchSpace .quantum width (.quantumSystems dimension) = 0 := by
  simp [coefficientScratchSpace, Field.Native.coefficientActiveSpace, rawScratchSpace,
    signedReductionSpaceLimit, signedReductionScratchSpace, signedReductionArithmeticSpace,
    negativeCorrectionScratchSpace, SpacePool.max, SpacePool.ofShape, shapeList_quantum]

/-- Allocating these actual classical cells adds no system of any quantum dimension. -/
lemma sharedSpace_quantumSystems (width rowCount : Nat) (dimension : ℕ+) :
    sharedSpace .quantum width rowCount (.quantumSystems dimension) = 0 := by
  simp [sharedSpace, sharedShapes, SpacePool.ofShape]

/-- All five complete arrays are classical storage rather than additional quantum systems. -/
lemma tableSpace_quantumSystems (width length : Nat) (dimension : ℕ+) :
    tableSpace .quantum width length (.quantumSystems dimension) = 0 := by
  simp [tableSpace, tableShapes, SpacePool.ofShape]

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer
