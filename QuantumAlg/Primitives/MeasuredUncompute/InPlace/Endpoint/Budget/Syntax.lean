/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Native.ForwardBudgetSyntax
import all QuantumAlg.Primitives.MAU.Multiplication.VariableGidney.Resources
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Literal allowance arithmetic shared by the two measured operations -/

namespace QuantumAlg.MeasuredUncompute

open MAU.Inversion.SharedEEA
open scoped BigOperators

/-- Map the reversed allocation index to its original physical wire. -/
macro "measuredInPlaceSeedWire% " width:term:max "," capacity:term:max "," index:term:max : term =>
  `(let reverse := $capacity - 1 - $index
    if reverse < $width + 6 then reverse else $width + reverse)

/-- Read the fixed length seed on the tail of the allocated complement. -/
macro "measuredInPlaceTailSeedBit% " argument:term:max "," wire:term:max : term =>
  `(let width : Nat := $argument
    let wire : Nat := $wire
    let start := 2 * (width + 3)
    if start ≤ wire ∧ wire < start + width.size then
      1 / 2 ^ (width.size - 1 - (wire - start)) % 2
    else 0)

/-- Read the fixed modulus and length seed at one physical wire. -/
macro "measuredInPlaceSeedBit% " modulus:term:max "," wire:term:max : term =>
  `(let modulus : Nat := $modulus
    let wire : Nat := $wire
    let width := modulus.size
    if wire < width then 0
    else if wire < width + 3 then
      (4 * 2 ^ width + modulus) / 2 ^ (width + 3 - 1 - wire) % 2
    else (measuredInPlaceTailSeedBit% width, wire))

/-- Count the fixed X seed on the exact newly allocated complement. -/
macro "measuredInPlaceSeedCount% " argument:term:max : term =>
  `(let modulus : Nat := $argument
    let width := modulus.size
    let capacity := (width + 6) + (4 * width.size + 5)
    ∑ index : Fin capacity,
      let wire := measuredInPlaceSeedWire% width, capacity, index.val
      if (measuredInPlaceSeedBit% modulus, wire) = 1 then 1 else 0)

/-- The established numerical allowance for one addressed variable multiplication stage. -/
macro "measuredInPlaceStageBound% " argument:term:max : term =>
  `(let width : Nat := $argument
    let biFlip := sharedEEABiFlipBudget% width
    let comparison := sharedEEAComparisonBudget% width
    let modularOffset := 3 * (2 * biFlip + 2 * comparison)
    let accumulate := if width ≤ 2 then 9 else 4 * modularOffset
    4 * (width * accumulate))

lemma literal_stageBound (width : Nat) :
    measuredInPlaceStageBound% width = MAU.Multiplication.VariableGidney.stageEventBound width :=
  rfl

end QuantumAlg.MeasuredUncompute
