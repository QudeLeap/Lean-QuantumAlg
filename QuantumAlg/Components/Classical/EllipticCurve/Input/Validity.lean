/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Input.Shape
import all QuantumAlg.Components.Classical.EllipticCurve.Representation.Model

/-!
# Mathematical validity of supplied elliptic-curve inputs

The existing finite-point discrete-logarithm instance supplies the curve,
prime subgroup order and subgroup-membership promise. Validity connects those
mathematical data to the six runtime fields. It supplies no executable input
reference, circuit constructor or chosen discrete logarithm.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Input

open ClassicalAlgorithms.EllipticCurve
open QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass

noncomputable section

/-- The original mathematical instance fitted to public field and scalar capacities. -/
structure Witness (width scalarWidth : Nat) where
  /-- The existing certified curve fitted to the field capacity. -/
  curve : CurveSpec width
  /-- The original finite generator and target, with known prime order and membership. -/
  instanceData : ECDLPInstance curve.curve
  /-- All scalars below the subgroup order fit in the declared scalar capacity. -/
  order_le_capacity : instanceData.subgroupOrder ≤ 2 ^ scalarWidth

namespace Witness

variable {width scalarWidth : Nat} (witness : Witness width scalarWidth)

/-- The extra bit represents the subgroup order even at the capacity endpoint. -/
def orderWord : Fin (2 ^ (scalarWidth + 1)) :=
  ⟨witness.instanceData.subgroupOrder, by
    have bounded := witness.order_le_capacity
    have positive := Nat.two_pow_pos scalarWidth
    rw [pow_succ]
    omega⟩

/-- The exact classical input described by the mathematical certificate. -/
def value : CShape.Value (shape width scalarWidth) :=
  pack (.unsignedWord witness.curve.field.extendedWord)
    (.unsignedWord (coordinateWord witness.curve witness.curve.curve.a))
    (.unsignedWord (coordinateWord witness.curve witness.curve.curve.b))
    (encodePoint witness.curve witness.instanceData.basePoint.toMathlib)
    (encodePoint witness.curve witness.instanceData.targetPoint.toMathlib)
    (.unsignedWord witness.orderWord)

end Witness

/-- Every supplied field is the canonical encoding of the same original instance. -/
def valid {width scalarWidth : Nat} (witness : Witness width scalarWidth)
    (input : CShape.Value (shape width scalarWidth)) : Prop :=
  input = witness.value

variable {width scalarWidth : Nat} (witness : Witness width scalarWidth)

/-- Every fitted original instance admits its exact raw input encoding. -/
lemma valid_value : valid witness witness.value := rfl

variable {input : CShape.Value (shape width scalarWidth)} (validInput : valid witness input)

include validInput

/-- The supplied modulus is the certified field modulus, without truncation. -/
lemma valid_modulus : (Value.modulus input).toNat = witness.curve.field.modulus := by
  change input = witness.value at validInput
  subst input
  rfl

/-- The supplied first coefficient is its canonical field representative. -/
lemma valid_coefficientA :
    (Value.coefficientA input).toNat = witness.curve.curve.a.val := by
  change input = witness.value at validInput
  subst input
  rfl

/-- The supplied second coefficient is its canonical field representative. -/
lemma valid_coefficientB :
    (Value.coefficientB input).toNat = witness.curve.curve.b.val := by
  change input = witness.value at validInput
  subst input
  rfl

/-- The complete supplied generator represents the original finite base point. -/
lemma valid_generator :
    PointRepresents witness.curve (Value.generator input)
      witness.instanceData.basePoint.toMathlib := by
  change input = witness.value at validInput
  subst input
  exact encodePoint_represents witness.curve witness.instanceData.basePoint.toMathlib

/-- The complete supplied target represents the original finite target point. -/
lemma valid_target :
    PointRepresents witness.curve (Value.target input)
      witness.instanceData.targetPoint.toMathlib := by
  change input = witness.value at validInput
  subst input
  exact encodePoint_represents witness.curve witness.instanceData.targetPoint.toMathlib

/-- The supplied order word contains the known subgroup order exactly. -/
lemma valid_order : (Value.order input).toNat = witness.instanceData.subgroupOrder := by
  change input = witness.value at validInput
  subst input
  rfl

/-- The same runtime order fits the scalar capacity used by bounded search. -/
lemma valid_order_le_capacity : (Value.order input).toNat ≤ 2 ^ scalarWidth := by
  rw [valid_order witness validInput]
  exact witness.order_le_capacity

/-- The order read from a valid input retains the original primality promise. -/
lemma valid_order_prime : (Value.order input).toNat.Prime := by
  rw [valid_order witness validInput]
  exact witness.instanceData.subgroupOrder_prime

/-- The runtime order is the actual order of the same original generator. -/
lemma valid_order_eq_orderOf :
    (Value.order input).toNat = orderOf witness.instanceData.basePoint.toGroupPoint := by
  rw [valid_order witness validInput]
  exact witness.instanceData.subgroupOrder_eq_orderOf

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Input
