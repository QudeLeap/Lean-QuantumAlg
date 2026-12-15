/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control.Resources.Support
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Mask.Resources.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Resources.Support
import all QuantumAlg.Core.Execution.Composition.Resources

/-! # Exact other event coordinates of both complete Call chronologies -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
namespace OtherResources
noncomputable section
open Execution EncodedBit
variable {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {allowAllocation : Bool}
  (focus : Resource.Event (StoredBits.model services))
  (noGate : ∀ coordinate, focus ≠ .gate coordinate)
  (noClassical : ∀ coordinate, focus ≠ .classicalOperation coordinate)
  (layout : Layout encoding capacity ctx) (children : FixedChildren ctx services allowAllocation)
include noGate noClassical

lemma reset_count
    (path : (reset (services := services) layout (allowAllocation := allowAllocation)).Path) :
    ResourcePool.count focus
      ((reset (services := services) layout (allowAllocation := allowAllocation)).resourcePool
        path) =
      if Resource.Event.measurement (model := StoredBits.model services) (2 : ℕ+) = focus
        then capacity else 0 := by
  unfold reset at path ⊢
  rw [Circuit.resourcePool_embed]
  exact layout.results.directReset_other_count focus noGate noClassical _
    layout.physical layout.sameWires (layout.words .numerator) (wordDistinct layout .numerator)
    path

lemma swap_zero
    (path : (swap (services := services) layout (allowAllocation := allowAllocation)).Path) :
    ResourcePool.count focus
      ((swap (services := services) layout (allowAllocation := allowAllocation)).resourcePool
        path) = 0 :=
  Control.OtherResources.native_zero focus noGate noClassical layout.window
    (Swap.windowProgram capacity) path

lemma phase_zero
    (forward : ∀ kind path, ResourcePool.count focus
      ((children.phaseForward kind).resourcePool path) = 0)
    (backward : ∀ kind path, ResourcePool.count focus
      ((children.phaseReverse kind).resourcePool path) = 0)
    (kind : Kind) (path : (phase layout children kind).Path) :
    ResourcePool.count focus ((phase layout children kind).resourcePool path) = 0 := by
  unfold phase MeasuredUncompute.Recompute.Hybrid.code
    MeasuredUncompute.Recompute.Hybrid.first MeasuredUncompute.Recompute.Hybrid.last at path ⊢
  rcases path with ⟨⟨computed, phased⟩, ⟨reversed, corrected⟩⟩
  rw [Circuit.resourcePool_count_seq, Circuit.resourcePool_count_seq,
    Circuit.resourcePool_count_seq]
  rw [forward, backward,
    MeasuredUncompute.Recompute.Hybrid.Mask.OtherResources.phase_zero focus noGate noClassical,
    MeasuredUncompute.Recompute.Hybrid.Mask.OtherResources.negative_zero focus noGate noClassical,
    Nat.zero_add]

lemma controlled_count (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (mode : Control.Mode)
    (body : Circuit (Control.model services) ctx ctx allowAllocation)
    (path : (controlled layout stream width bounded mode body).Path) :
    ResourcePool.count focus
      ((controlled layout stream width bounded mode body).resourcePool path) =
      ResourcePool.count focus (body.resourcePool path.2.1) :=
  Control.OtherResources.code_count focus noGate noClassical layout.window
    stream width bounded mode body path

lemma code_count
    (normal : ∀ path, ResourcePool.count focus (children.normalForward.resourcePool path) = 0)
    (computed : ∀ path, ResourcePool.count focus (children.reusedForward.resourcePool path) = 0)
    (reversed : ∀ path, ResourcePool.count focus (children.reusedBackward.resourcePool path) = 0)
    (saved : ∀ kind path, ResourcePool.count focus ((children.save kind).resourcePool path) = 0)
    (forward : ∀ kind path, ResourcePool.count focus
      ((children.phaseForward kind).resourcePool path) = 0)
    (backward : ∀ kind path, ResourcePool.count focus
      ((children.phaseReverse kind).resourcePool path) = 0)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (kind : Kind)
    (path : (code layout children stream width bounded kind).Path) :
    ResourcePool.count focus ((code layout children stream width bounded kind).resourcePool path) =
      if Resource.Event.measurement (model := StoredBits.model services) (2 : ℕ+) = focus
        then capacity else 0 := by
  cases kind
  all_goals
    unfold code beforeReset tail at path ⊢
    dsimp only [divisionTail, multiplicationTail] at path ⊢
    simp only [Circuit.resourcePool_count_seq,
      controlled_count focus noGate noClassical, phase_zero focus noGate noClassical
        layout children forward backward, reset_count focus noGate noClassical,
      swap_zero focus noGate noClassical, normal, computed, reversed, saved,
      Nat.zero_add, Nat.add_zero]
end
end OtherResources
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
