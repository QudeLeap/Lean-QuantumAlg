/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Ports
import all QuantumAlg.Primitives.MAU.Addition.HRS.Carry.Stored

/-!
# The original paid HRS carry under static source and literal-zero constant ports

This uses the existing actual carry chunk list and its actual dirty-helper
native instructions. Only selectors are statically remapped. Constant values
occur exclusively in literal-word proofs, never in executable constructors.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldPorts

noncomputable section

open Execution EncodedBit GateSpec MAU.Addition.HRS

private lemma prefix_interpreted (width index : Nat) (bound : index + 2 ≤ width)
    (values : Fin width → Bool) (constant : Fin (2 ^ width))
    (consistent : ∀ bit, values bit = constant.val.testBit bit.val) :
    interpretedWord values (Carry.Stored.prefixChunks width index bound) =
      carryPrefix width constant index bound := by
  induction index with
  | zero =>
      simp [Carry.Stored.prefixChunks, interpretedWord, carryPrefix, baseCarryGates, consistent]
  | succ index ih =>
      dsimp only [Carry.Stored.prefixChunks, carryPrefixInput, carryPrefixWork]
      rw [interpretedWord_append, interpretedWord_append, ih]
      simp [interpretedWord, carryPrefix, carryPrefixInput, carryPrefixWork,
        propagateCarryGates, consistent, List.append_assoc]

/-- The literal original carry includes its optimized first stage and complete lower cleanup. -/
lemma carry_interpreted (width : Nat) (values : Fin width → Bool)
    (constant : Fin (2 ^ width))
    (consistent : ∀ bit, values bit = constant.val.testBit bit.val) :
    interpretedWord values (Carry.Stored.carryChunks width) = carryGates width constant := by
  cases width with
  | zero => rfl
  | succ width =>
      cases width with
      | zero => simp [Carry.Stored.carryChunks, interpretedWord, carryGates, consistent]
      | succ width =>
          rw [Carry.Stored.carryChunks, interpretedWord_append, interpretedWord_reverse,
            prefix_interpreted _ _ _ _ _ consistent]
          cases width with
          | zero => rfl
          | succ width =>
              rw [Carry.Stored.lowerChunks, prefix_interpreted _ _ _ _ _ consistent]
              rfl

/-- Actual stored carry construction takes widths and static ports, independently of all Stores. -/
def carryChunks (width : Nat) {sourceCount : Nat} (ports : Fin width → Port sourceCount) :
    List (StoredNative.Chunk (carryEncoding width) sourceCount) :=
  remap ports (Carry.Stored.carryChunks width)

/-- Every actual paid source selection produces the original complete carry word literally. -/
lemma carry_word (width : Nat) {sourceCount : Nat} (ports : Fin width → Port sourceCount)
    {ctx : RuntimeCtx .quantum} (inputs : Fin sourceCount → CInputRef ctx .bit)
    (store : Store ctx) (constant : Fin (2 ^ width))
    (consistent : ∀ bit, portValue inputs store (ports bit) = constant.val.testBit bit.val) :
    StoredNative.word inputs (carryChunks width ports) store = carryGates width constant := by
  rw [carryChunks, remap_word]
  exact carry_interpreted width _ constant consistent

end

end Inversion.Runtime.FoldPorts

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
