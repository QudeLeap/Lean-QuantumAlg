/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Pair
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Pivot
import all QuantumAlg.Core.Base.Accounting.Weighted
import Lean.Elab.Tactic.Omega

/-! # Every syntactic stored-child path counts only its real native mask pulses -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

open Execution

noncomputable section

namespace MaskSelection

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum} {count : Nat}
  (flags : Fin count → CInputRef ctx .bit)
  (child : Fin count → Body gates oracles operations services ctx)
  (empty : Body gates oracles operations services ctx)

/-- Every complete path selects a counted subtree, including arbitrary syntactic choices. -/
lemma weighted_le (positions : List (Fin count)) (weight : Resource.Event
  (Model gates oracles operations services) → Nat)
    (limit : Nat)
    (selected : ∀ index path,
      ResourcePool.weightedCount weight ((child index).resourcePool path) ≤ limit)
    (absent : ∀ path, ResourcePool.weightedCount weight (empty.resourcePool path) ≤ limit)
    (path : (code flags child empty positions).Path) :
    ResourcePool.weightedCount weight ((code flags child empty positions).resourcePool path) ≤
      limit := by
  induction positions with
  | nil => exact absent path
  | cons index rest ih =>
      cases path with
      | inl selectedPath => exact selected index selectedPath
      | inr laterPath => exact ih laterPath

end MaskSelection

namespace MaskPair

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {leftWidth rightWidth : Nat}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (leftBit : Fin leftWidth → EncodedBit encoding) (rightBit : Fin rightWidth → EncodedBit encoding)
  (apart : ∀ left right, (leftBit left).wire ≠ (rightBit right).wire)
  (leftFlag : Fin leftWidth → CInputRef ctx .bit) (rightFlag : Fin rightWidth → CInputRef ctx .bit)

private lemma skip_weight (weight : Resource.Event (Model oracles services) → Nat)
    (path : (skip (oracles := oracles) (services := services) (ctx := ctx)).Path) :
    ResourcePool.weightedCount weight ((skip (ctx := ctx)).resourcePool path) = 0 := rfl

private lemma cnot_weight (left : Fin leftWidth) (right : Fin rightWidth)
    (weight : Resource.Event (Model oracles services) → Nat)
    (path : (flip (oracles := oracles) (services := services)
      physical sameWires leftBit rightBit apart left right).Path) :
    ResourcePool.weightedCount weight
      ((flip physical sameWires leftBit rightBit apart left right).resourcePool path) =
      weight (.gate .cnot) := by
  change ResourcePool.weightedCount weight
    (ResourcePool.ofList ((flipProgram physical sameWires leftBit rightBit apart left
      right).eventTrace
      BitWord.model services)) = _
  rw [unitaryOfEqualWires_trace]
  rfl

/-- A fixed interval contributes at most one CNOT to every complete path. -/
lemma weightedCount_le (weight : Resource.Event (Model oracles services) → Nat)
    (path : (code (oracles := oracles) (services := services)
      physical sameWires leftBit rightBit apart leftFlag rightFlag).Path) :
    ResourcePool.weightedCount weight
      ((code physical sameWires leftBit rightBit apart leftFlag rightFlag).resourcePool path) ≤
      weight (.gate .cnot) := by
  have absent (selected : (skip (oracles := oracles) (services := services) (ctx := ctx)).Path) :
      ResourcePool.weightedCount weight ((skip (ctx := ctx)).resourcePool selected) ≤
        weight (.gate .cnot) := by
    rw [skip_weight]
    exact Nat.zero_le _
  unfold code at path ⊢
  apply MaskSelection.weighted_le _ _ _ _ _ _ _ absent path
  intro left selected
  unfold rightCode at selected ⊢
  exact MaskSelection.weighted_le _ _ _ _ _ _ (fun right child =>
    (cnot_weight physical sameWires leftBit rightBit apart left right weight child).le)
    absent selected

end MaskPair

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
