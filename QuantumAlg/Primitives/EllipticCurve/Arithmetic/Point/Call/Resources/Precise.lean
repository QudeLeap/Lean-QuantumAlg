/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control.Resources.Precise
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Swap.Resources.Counts
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Resources.Counts
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Mask.Resources.Counts
import all QuantumAlg.Core.Execution.Composition.Resources

/-! # Coordinate-specific actual Call bounds retain full resets and stored-mask feedback -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
namespace PreciseNativeCounts
noncomputable section
open Execution EncodedBit

def resetBound (coordinate : AlgorithmGate.Coordinate) (capacity : Nat) : Nat :=
  if coordinate = .singleQubit then 2 * capacity else 0

def swapBound (coordinate : AlgorithmGate.Coordinate) (capacity : Nat) : Nat :=
  if coordinate = .cnot then 3 * capacity else 0

def maskBound : AlgorithmGate.Coordinate → Nat → Nat
  | .toffoli, _ => 0
  | .cnot, capacity => capacity
  | .singleQubit, capacity => 3 * capacity + 2

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {allowAllocation : Bool}
  (layout : Layout encoding capacity ctx) (children : FixedChildren ctx services allowAllocation)
  (coordinate : AlgorithmGate.Coordinate)

lemma reset_gate_count_le
    (path : (reset (services := services) layout (allowAllocation := allowAllocation)).Path) :
    ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((reset (services := services) layout (allowAllocation := allowAllocation)).resourcePool
        path) ≤ resetBound coordinate capacity := by
  unfold reset at path ⊢
  rw [Circuit.resourcePool_embed]
  have actual := layout.results.directReset_gate_count_le _ layout.physical layout.sameWires
    (layout.words .numerator) (wordDistinct layout .numerator) coordinate path
  cases coordinate <;> exact actual

lemma swap_gate_count_le
    (path : (swap (services := services) layout (allowAllocation := allowAllocation)).Path) :
    ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((swap (services := services) layout (allowAllocation := allowAllocation)).resourcePool
        path) ≤ swapBound coordinate capacity := by
  unfold swap at path ⊢
  rw [Control.PreciseResources.native_count]
  have trace := (Swap.windowFrame capacity).program_eventTrace (QubitLayout.canonical _) .empty
  change (Swap.windowProgram capacity).eventTrace =
    List.replicate (3 * capacity) (.gate .cnot) at trace
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost, trace,
    ResourcePool.ofList_replicate, ResourcePool.count_scale, ResourcePool.count_singleton]
  cases coordinate <;> simp [swapBound]

lemma phase_gate_count_le (bound : Nat)
    (forward : ∀ kind path, ResourcePool.count (model := Control.model services) (.gate coordinate)
      (((children.phaseForward kind)).resourcePool path) ≤ bound)
    (backward : ∀ kind path, ResourcePool.count (model := Control.model services) (.gate coordinate)
      (((children.phaseReverse kind)).resourcePool path) ≤ bound)
    (kind : Kind) (path : (phase layout children kind).Path) :
    ResourcePool.count (model := Control.model services) (.gate coordinate)
      (((phase layout children kind)).resourcePool path) ≤
      2 * bound + maskBound coordinate capacity := by
  unfold phase MeasuredUncompute.Recompute.Hybrid.code
    MeasuredUncompute.Recompute.Hybrid.first MeasuredUncompute.Recompute.Hybrid.last at path ⊢
  rcases path with ⟨⟨computed, phased⟩, ⟨reversed, corrected⟩⟩
  rw [Circuit.resourcePool_count_seq, Circuit.resourcePool_count_seq,
    Circuit.resourcePool_count_seq]
  dsimp only [Prod.fst, Prod.snd]
  have first := forward kind computed
  have last := backward kind reversed
  have p := MeasuredUncompute.Recompute.Hybrid.Mask.NativeCounts.phase_count
    (services := services) (allowAllocation := allowAllocation)
    layout.physical layout.sameWires (layout.words .numerator)
    (.storage layout.results.mask.toCStorageRef) layout.phaseScratch coordinate phased
  have n := MeasuredUncompute.Recompute.Hybrid.Mask.NativeCounts.negative_count
    (services := services) (allowAllocation := allowAllocation)
    layout.physical layout.sameWires (layout.selector kind) (layout.words .work1)
    (layout.selectorSaved kind) (.storage layout.results.mask.toCStorageRef)
    layout.phaseScratch coordinate corrected
  cases coordinate <;> simp only [maskBound, ite_true, ite_false, reduceCtorEq] at p n ⊢ <;>
    omega

variable (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)

lemma controlled_gate_count_le (mode : Control.Mode)
    (body : Circuit (Control.model services) ctx ctx allowAllocation) (bound : Nat)
    (boundedBody : ∀ path, ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((body).resourcePool path) ≤ bound)
    (path : (controlled layout stream width bounded mode body).Path) :
    ResourcePool.count (model := Control.model services) (.gate coordinate)
      (((controlled layout stream width bounded mode body)).resourcePool path) ≤
      bound + 2 * Control.PreciseResources.transferCount mode coordinate width :=
  (Control.PreciseResources.code_count capacity layout.window stream width bounded
    mode body coordinate path).trans_le
    (Nat.add_le_add_right (boundedBody path.2.1) _)

lemma divisionTail_gate_count_le (eea phaseBound : Nat)
    (reverseBound : ∀ path, ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((children.reusedBackward).resourcePool path) ≤ eea)
    (forward : ∀ kind path, ResourcePool.count (model := Control.model services) (.gate coordinate)
      (((children.phaseForward kind)).resourcePool path) ≤ phaseBound)
    (backward : ∀ kind path, ResourcePool.count (model := Control.model services) (.gate coordinate)
      (((children.phaseReverse kind)).resourcePool path) ≤ phaseBound)
    (path : (divisionTail layout children stream width bounded).Path) :
    ResourcePool.count (model := Control.model services) (.gate coordinate)
      (((divisionTail layout children stream width bounded)).resourcePool path) ≤
      (eea + 2 * Control.PreciseResources.transferCount .temporary coordinate width) +
        (2 * phaseBound + maskBound coordinate capacity) + swapBound coordinate capacity := by
  unfold divisionTail at path ⊢
  rcases path with ⟨reversed, phased, swapped⟩
  rw [Circuit.resourcePool_count_seq, Circuit.resourcePool_count_seq]
  dsimp only [Prod.fst, Prod.snd]
  have r := controlled_gate_count_le layout coordinate stream width bounded .temporary
    children.reusedBackward eea reverseBound reversed
  have p := phase_gate_count_le layout children coordinate phaseBound
    forward backward .division phased
  have s := swap_gate_count_le layout coordinate swapped
  omega

lemma multiplicationTail_gate_count_le (eea phaseBound : Nat)
    (forwardBound : ∀ path, ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((children.reusedForward).resourcePool path) ≤ eea)
    (reverseBound : ∀ path, ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((children.reusedBackward).resourcePool path) ≤ eea)
    (forward : ∀ kind path, ResourcePool.count (model := Control.model services) (.gate coordinate)
      (((children.phaseForward kind)).resourcePool path) ≤ phaseBound)
    (backward : ∀ kind path, ResourcePool.count (model := Control.model services) (.gate coordinate)
      (((children.phaseReverse kind)).resourcePool path) ≤ phaseBound)
    (path : (multiplicationTail layout children stream width bounded).Path) :
    ResourcePool.count (model := Control.model services) (.gate coordinate)
      (((multiplicationTail layout children stream width bounded)).resourcePool path) ≤
      2 * (eea + 2 * Control.PreciseResources.transferCount .normal coordinate width) +
        (2 * phaseBound + maskBound coordinate capacity) + swapBound coordinate capacity := by
  unfold multiplicationTail at path ⊢
  rcases path with ⟨computed, phased, reversed, swapped⟩
  rw [Circuit.resourcePool_count_seq, Circuit.resourcePool_count_seq,
    Circuit.resourcePool_count_seq]
  dsimp only [Prod.fst, Prod.snd]
  have f := controlled_gate_count_le layout coordinate stream width bounded .normal
    children.reusedForward eea forwardBound computed
  have r := controlled_gate_count_le layout coordinate stream width bounded .normal
    children.reusedBackward eea reverseBound reversed
  have p := phase_gate_count_le layout children coordinate phaseBound
    forward backward .multiplication phased
  have s := swap_gate_count_le layout coordinate swapped
  omega

lemma code_gate_count_le (eea saveBound phaseBound : Nat)
    (normalBound : ∀ path, ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((children.normalForward).resourcePool path) ≤ eea)
    (forwardBound : ∀ path, ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((children.reusedForward).resourcePool path) ≤ eea)
    (reverseBound : ∀ path, ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((children.reusedBackward).resourcePool path) ≤ eea)
    (saved : ∀ kind path, ResourcePool.count (model := Control.model services) (.gate coordinate)
      (((children.save kind)).resourcePool path) ≤ saveBound)
    (forward : ∀ kind path, ResourcePool.count (model := Control.model services) (.gate coordinate)
      (((children.phaseForward kind)).resourcePool path) ≤ phaseBound)
    (backward : ∀ kind path, ResourcePool.count (model := Control.model services) (.gate coordinate)
      (((children.phaseReverse kind)).resourcePool path) ≤ phaseBound)
    (kind : Kind) (path : (code layout children stream width bounded kind).Path) :
    ResourcePool.count (model := Control.model services) (.gate coordinate)
      (((code layout children stream width bounded kind)).resourcePool path) ≤
      2 * (eea + 2 * Control.PreciseResources.transferCount
        (if kind = .division then .temporary else .normal) coordinate width) + saveBound +
        (2 * phaseBound + maskBound coordinate capacity) + resetBound coordinate capacity +
        swapBound coordinate capacity := by
  unfold code at path ⊢
  rcases path with ⟨before, resetPath, after⟩
  rw [Circuit.resourcePool_count_seq, Circuit.resourcePool_count_seq]
  dsimp only [Prod.fst, Prod.snd]
  have resetBound := reset_gate_count_le layout coordinate resetPath
  cases kind with
  | division =>
      simp only [ite_true]
      change ResourcePool.count (model := Control.model services) (.gate coordinate)
          (((controlled layout stream width bounded .temporary children.normalForward).seq
            (children.save .division)).resourcePool before) +
        (ResourcePool.count (model := Control.model services) (.gate coordinate)
          ((reset (services := services) layout
            (allowAllocation := allowAllocation)).resourcePool resetPath) +
          ResourcePool.count (model := Control.model services) (.gate coordinate)
            ((divisionTail layout children stream width bounded).resourcePool after)) ≤ _
      rcases before with ⟨computed, copied⟩
      rw [Circuit.resourcePool_count_seq]
      dsimp only [Prod.fst, Prod.snd]
      have first := controlled_gate_count_le layout coordinate stream width bounded .temporary
        children.normalForward eea normalBound computed
      have save := saved .division copied
      have tail := divisionTail_gate_count_le layout children coordinate stream width bounded
        eea phaseBound reverseBound forward backward after
      omega
  | multiplication =>
      simp only [reduceCtorEq, ite_false]
      change ResourcePool.count (model := Control.model services) (.gate coordinate)
          ((children.save .multiplication).resourcePool before) +
        (ResourcePool.count (model := Control.model services) (.gate coordinate)
          ((reset (services := services) layout
            (allowAllocation := allowAllocation)).resourcePool resetPath) +
          ResourcePool.count (model := Control.model services) (.gate coordinate)
            ((multiplicationTail layout children stream width bounded).resourcePool after)) ≤ _
      have save := saved .multiplication before
      have tail := multiplicationTail_gate_count_le layout children coordinate stream width bounded
        eea phaseBound forwardBound reverseBound forward backward after
      omega
end
end PreciseNativeCounts
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
