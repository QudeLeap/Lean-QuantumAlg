/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Pair
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Static size of all stored CNOT selection branches -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskPair

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {oracles : OracleModel} {services : ClassicalOracleModel} {leftWidth rightWidth : Nat}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (leftBit : Fin leftWidth → EncodedBit encoding) (rightBit : Fin rightWidth → EncodedBit encoding)
  (apart : ∀ left right, (leftBit left).wire ≠ (rightBit right).wire)
  (leftFlag : Fin leftWidth → CInputRef ctx .bit) (rightFlag : Fin rightWidth → CInputRef ctx .bit)

private lemma constant_sum {Index : Type} (positions : List Index) (size : Nat) :
    (positions.map (fun _ => size)).sum = positions.length * size := by
  induction positions with
  | nil => simp
  | cons first rest ih => simp [Nat.succ_mul, Nat.add_comm]

private lemma right_size (left : Fin leftWidth) :
    (rightCode (oracles := oracles) (services := services)
      physical sameWires leftBit rightBit apart rightFlag left).size = 2 + rightWidth * 4 := by
  rw [rightCode, MaskSelection.size_eq]
  have leaves (right : Fin rightWidth) :
      1 + (flip (oracles := oracles) (services := services)
        physical sameWires leftBit rightBit apart left right).size = 4 := by
    change 1 + (1 + (flipProgram physical sameWires leftBit rightBit apart left right).size) = _
    rw [unitaryOfEqualWires_size]
    rfl
  simp only [leaves, constant_sum, leftPositions, List.length_ofFn]
  rfl

/-- Count the left dispatches, the right dispatches, and every stored child program. -/
lemma code_size :
    (code (oracles := oracles) (services := services)
      physical sameWires leftBit rightBit apart leftFlag rightFlag).size =
      2 + leftWidth * (3 + rightWidth * 4) := by
  rw [code, MaskSelection.size_eq]
  simp only [right_size, constant_sum, leftPositions, List.length_ofFn]
  change 2 + leftWidth * (1 + (2 + rightWidth * 4)) = _
  rw [← Nat.add_assoc 1 2]

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskPair
