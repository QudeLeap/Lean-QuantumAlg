/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete.Resources
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Resources

/-!
# Actual native event and duration bounds for scalar multiplication

Each declared slot includes its real doubling and the stored-bit choice of
addition or identity. Their actual complete-addition allowances compose
with the two actual infinity instructions. Fresh result allocation adds no
native operation. Exact duration equations use the same actual event trace.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime

open Execution ClassicalAlgorithms.EllipticCurve

noncomputable section

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width scalarWidth : Nat}

/-- Two actual initialization events and both actual additions in every declared slot. -/
def scalarEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width scalarWidth : Nat) : ResourcePool model :=
  ResourcePool.ofList (Add.Native.infinityTrace model width) +
    ResourcePool.scale scalarWidth
      (Add.Native.Runtime.additionEnvelope model width + Add.Native.Runtime.additionEnvelope
          model width)

/-- Actual serial durations preserve all scalar slots, including leading zero bits. -/
def scalarDepthLimit {model : ExecutionModel} [BitWord.Selected model]
    (width scalarWidth : Nat)
    (duration : Resource.Event model → Nat) : Nat :=
  ((Add.Native.infinityTrace model width).map duration).sum +
    scalarWidth * (Add.Native.Runtime.additionDepthLimit width duration +
      Add.Native.Runtime.additionDepthLimit width duration)

private lemma scalarSelected_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (bit : CInputRef ctx .bit)
    (path : (scalarSelected modulus curveA point accumulator bit).Path) :
    (scalarSelected modulus curveA point accumulator bit).resourcePool path ≤
      Add.Native.Runtime.additionEnvelope model width := by
  cases path with
  | inl actual => exact Add.Native.Runtime.addInto_pool_le modulus curveA _ point accumulator actual
  | inr _ => exact Multiset.zero_le _

private lemma scalarSlot_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (index : Fin scalarWidth) (path : (scalarSlot modulus curveA bits point accumulator
        index).Path) :
    (scalarSlot modulus curveA bits point accumulator index).resourcePool path ≤
      Add.Native.Runtime.additionEnvelope model width + Add.Native.Runtime.additionEnvelope
          model width := by
  change ResourcePool.ofList (_ ++ _) ≤ _
  rw [ResourcePool.ofList_append]
  exact add_le_add (Add.Native.Runtime.addInto_pool_le modulus curveA _ _ accumulator path.1)
    (scalarSelected_pool_le modulus curveA point accumulator (.vectorGet bits index) path.2)

/-- Every real path meets the actual two-call allowance of every declared scalar slot. -/
lemma scalarInto_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (path : (scalarInto modulus curveA bits point accumulator).Path) :
    (scalarInto modulus curveA bits point accumulator).resourcePool path ≤
      scalarEnvelope model width scalarWidth := by
  change ResourcePool.ofList (_ ++ _) ≤ _
  rw [ResourcePool.ofList_append]
  exact add_le_add (Add.Native.infinityInto_resourcePool accumulator path.1).le
    (Circuit.forRange_pool_le scalarWidth (scalarSlot modulus curveA bits point accumulator) _
      (scalarSlot_pool_le modulus curveA bits point accumulator) path.2)

private lemma scalarSelected_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (bit : CInputRef ctx .bit) (duration : Resource.Event model → Nat)
    (path : (scalarSelected modulus curveA point accumulator bit).Path) :
    (scalarSelected modulus curveA point accumulator bit).depth duration path ≤
      Add.Native.Runtime.additionDepthLimit width duration := by
  cases path with
  | inl actual =>
      exact Add.Native.Runtime.addInto_depth_le modulus curveA _ point accumulator duration actual
  | inr _ => exact Nat.zero_le _

private lemma scalarSlot_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (index : Fin scalarWidth) (duration : Resource.Event model → Nat)
    (path : (scalarSlot modulus curveA bits point accumulator index).Path) :
    (scalarSlot modulus curveA bits point accumulator index).depth duration path ≤
      Add.Native.Runtime.additionDepthLimit width duration +
          Add.Native.Runtime.additionDepthLimit width duration :=
  Nat.add_le_add (Add.Native.Runtime.addInto_depth_le modulus curveA _ _ accumulator duration
      path.1)
    (scalarSelected_depth_le modulus curveA point accumulator
      (.vectorGet bits index) duration path.2)

/-- Native durations compose along the same real scalar program, without parallel shortcuts. -/
lemma scalarInto_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat) (path : (scalarInto modulus curveA bits point
        accumulator).Path) :
    (scalarInto modulus curveA bits point accumulator).depth duration path ≤
      scalarDepthLimit width scalarWidth duration := by
  have folded := Circuit.forRange_depth_le_sum scalarWidth
    (scalarSlot modulus curveA bits point accumulator) duration
    (fun _ => Add.Native.Runtime.additionDepthLimit width duration +
      Add.Native.Runtime.additionDepthLimit width duration)
    (fun index => scalarSlot_depth_le modulus curveA bits point accumulator index duration) path.2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at folded
  exact Nat.add_le_add (Add.Native.infinityInto_depth accumulator duration path.1).le folded

private lemma scalarSelected_duration_eventTrace
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (bit : CInputRef ctx .bit) (duration : Resource.Event model → Nat)
    (path : (scalarSelected modulus curveA point accumulator bit).Path) :
    (scalarSelected modulus curveA point accumulator bit).depth duration path =
      (((scalarSelected modulus curveA point accumulator bit).eventTrace path).map
          duration).sum := by
  cases path with
  | inl actual =>
      exact Add.Native.Runtime.addInto_duration_eventTrace modulus curveA _ point accumulator
        duration actual
  | inr _ => rfl

private lemma scalarSlot_duration_eventTrace (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (index : Fin scalarWidth) (duration : Resource.Event model → Nat)
    (path : (scalarSlot modulus curveA bits point accumulator index).Path) :
    (scalarSlot modulus curveA bits point accumulator index).depth duration path =
      (((scalarSlot modulus curveA bits point accumulator index).eventTrace path).map
          duration).sum := by
  change _ + _ = (List.map duration (_ ++ _)).sum
  rw [List.map_append, List.sum_append]
  exact congrArg₂ (· + ·)
    (Add.Native.Runtime.addInto_duration_eventTrace modulus curveA _ _ accumulator duration path.1)
    (scalarSelected_duration_eventTrace modulus curveA point accumulator
      (.vectorGet bits index) duration path.2)

/-- Complete dependency depth equals the durations of precisely the same executed native events. -/
lemma scalarInto_duration_eventTrace (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat) (path : (scalarInto modulus curveA bits point
        accumulator).Path) :
    (scalarInto modulus curveA bits point accumulator).depth duration path =
      (((scalarInto modulus curveA bits point accumulator).eventTrace path).map duration).sum := by
  change _ + _ = (List.map duration (_ ++ _)).sum
  rw [List.map_append, List.sum_append]
  refine congrArg₂ (· + ·) ?_
    (Circuit.forRange_duration_eventTrace scalarWidth (scalarSlot modulus curveA bits point
        accumulator)
      duration (fun index => scalarSlot_duration_eventTrace modulus curveA bits point
          accumulator index
        duration) path.2)
  rw [Add.Native.infinityInto_eventTrace]
  exact Add.Native.infinityInto_depth accumulator duration path.1

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime
