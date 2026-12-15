/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Algorithm.ClassicalOp
import Lean.Elab.Tactic.Omega

/-!
# Capacity-parametric elliptic-curve input values

One record contains the modulus, two curve coefficients, generator, target and
known subgroup order. The two points retain the nominal infinity tag and both
coordinate words. Values carry no curve certificate or subgroup proof.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Input

/-- The six input fields, grouped as curve parameters and point/order data. -/
def shape (width scalarWidth : Nat) : CShape :=
  .product
    (.product (.unsignedWord (width + 1))
      (.product (.unsignedWord width) (.unsignedWord width)))
    (.product
      (.product (.ellipticCurvePoint width) (.ellipticCurvePoint width))
      (.unsignedWord (scalarWidth + 1)))

/-- All six raw fields occupy their complete declared capacities. -/
lemma shape_bitWidth (width scalarWidth : Nat) :
    (shape width scalarWidth).bitWidth = 7 * width + scalarWidth + 4 := by
  simp only [shape, CShape.bitWidth]
  omega

/-- Assemble raw values without decoding, normalizing or copying runtime storage. -/
def pack {width scalarWidth : Nat}
    (modulus : CShape.Word (width + 1))
    (coefficientA coefficientB : CShape.Word width)
    (generator target : CShape.Value (.ellipticCurvePoint width))
    (order : CShape.Word (scalarWidth + 1)) : CShape.Value (shape width scalarWidth) :=
  .product (.product modulus (.product coefficientA coefficientB))
    (.product (.product generator target) order)

namespace Value

variable {width scalarWidth : Nat} (input : CShape.Value (shape width scalarWidth))

/-- The original full-width modulus value. -/
def modulus : CShape.Word (width + 1) := input.first.first

/-- The original first curve coefficient. -/
def coefficientA : CShape.Word width := input.first.second.first

/-- The original second curve coefficient. -/
def coefficientB : CShape.Word width := input.first.second.second

/-- The complete nominal generator point, including its tag. -/
def generator : CShape.Value (.ellipticCurvePoint width) := input.second.first.first

/-- The complete nominal target point, including its tag. -/
def target : CShape.Value (.ellipticCurvePoint width) := input.second.first.second

/-- The supplied order word retains the extra capacity-endpoint bit. -/
def order : CShape.Word (scalarWidth + 1) := input.second.second

end Value

end QuantumAlg.ClassicalRoutines.EllipticCurve.Input
