/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Pair
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Pivot
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.SelectionLaw

/-! # Selected interval and pivot operators expose their first active physical positions -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

open Execution

noncomputable section

namespace MaskPair

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {leftWidth rightWidth : Nat}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (leftBit : Fin leftWidth → EncodedBit encoding) (rightBit : Fin rightWidth → EncodedBit encoding)
  (apart : ∀ left right, (leftBit left).wire ≠ (rightBit right).wire)
  (leftFlag : Fin leftWidth → CInputRef ctx .bit) (rightFlag : Fin rightWidth → CInputRef ctx .bit)

private def firstPosition {count : Nat} (flags : Fin count → CInputRef ctx .bit)
    (store : Store ctx) : Option (Fin count) :=
  (leftPositions count).find? (fun index => (store.read (flags index)).toBool)

private lemma rightOperator_eq_first (environment : oracles.Interpretation)
    (left : Fin leftWidth) (store : Store ctx) :
    rightOperator physical sameWires leftBit rightBit apart rightFlag environment left store =
      match firstPosition rightFlag store with
      | none => identityOperator (ctx := ctx) oracles environment
      | some right => flipOperator physical sameWires leftBit rightBit apart environment left
        right :=
  MaskSelection.operator_eq_find rightFlag
    (fun right _ => flipOperator physical sameWires leftBit rightBit apart environment left right)
    (fun _ => identityOperator (ctx := ctx) oracles environment) store (leftPositions rightWidth)

/-- The exact interval has a native CNOT iff both original children own an active flag. -/
lemma operator_eq_first (environment : oracles.Interpretation) (store : Store ctx) :
    operator physical sameWires leftBit rightBit apart leftFlag rightFlag environment store =
      match firstPosition leftFlag store, firstPosition rightFlag store with
      | some left, some right =>
        flipOperator physical sameWires leftBit rightBit apart environment left right
      | _, _ => identityOperator (ctx := ctx) oracles environment := by
  unfold operator
  rw [MaskSelection.operator_eq_find]
  change (match firstPosition leftFlag store with
    | none => identityOperator (ctx := ctx) oracles environment
    | some left => rightOperator physical sameWires leftBit rightBit apart rightFlag
      environment left store) = _
  cases firstPosition leftFlag store with
  | none => cases firstPosition rightFlag store <;> rfl
  | some left =>
      change rightOperator physical sameWires leftBit rightBit apart rightFlag
        environment left store = _
      rw [rightOperator_eq_first]
      cases firstPosition rightFlag store <;> rfl

end MaskPair

namespace MaskPivot

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {count : Nat}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (selector : EncodedBit encoding) (target : Fin count → EncodedBit encoding)
  (outside : ∀ index, selector.wire ≠ (target index).wire)
  (flags : Fin count → CInputRef ctx .bit) (phase : Bool)

/-- The actual center acts on the first active position of the whole original physical word. -/
lemma operator_eq_first (environment : oracles.Interpretation) (store : Store ctx) :
    operator physical sameWires selector target outside flags phase environment store =
      match MaskPair.firstPosition flags store with
      | none => MaskPair.identityOperator (ctx := ctx) oracles environment
      | some index => (gate physical sameWires selector target outside phase index).matrix
          environment := by
  unfold operator
  rw [MaskSelection.operator_eq_find]
  rfl

end MaskPivot

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
