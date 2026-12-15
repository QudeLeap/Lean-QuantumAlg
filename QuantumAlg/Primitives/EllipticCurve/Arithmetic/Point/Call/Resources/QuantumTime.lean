/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control.Resources.QuantumTime
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Resources.QuantumTime
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Mask.Resources.Allocation

/-! # Actual complete Call quantum time for either allocation permission -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
namespace QuantumResources
noncomputable section
open Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {allowAllocation : Bool}
  (layout : Layout encoding capacity ctx) (children : FixedChildren ctx services allowAllocation)

lemma reset_quantumTime_le
    (path : (reset (services := services) layout (allowAllocation := allowAllocation)).Path) :
    (reset (services := services) layout (allowAllocation := allowAllocation)).quantumTime
        path ≤ 2 := by
  unfold reset at path ⊢
  rw [Circuit.quantumTime_embed]
  exact layout.results.directReset_quantumTime_le _ layout.physical layout.sameWires
    (layout.words .numerator) (wordDistinct layout .numerator) path

lemma swap_quantumTime_le
    (path : (swap (services := services) layout (allowAllocation := allowAllocation)).Path) :
    (swap (services := services) layout (allowAllocation := allowAllocation)).quantumTime
        path ≤ 3 := by
  unfold swap at path ⊢
  rw [Control.native_quantumTime, Swap.windowProgram_quantumTime]
  split <;> omega

lemma phase_quantumTime_le (bound : Nat)
    (forward : ∀ kind path, (children.phaseForward kind).quantumTime path ≤ bound)
    (backward : ∀ kind path, (children.phaseReverse kind).quantumTime path ≤ bound)
    (kind : Kind) (path : (phase layout children kind).Path) :
    (phase layout children kind).quantumTime path ≤ 2 * bound + 4 * capacity + 2 := by
  unfold phase MeasuredUncompute.Recompute.Hybrid.code
    MeasuredUncompute.Recompute.Hybrid.first MeasuredUncompute.Recompute.Hybrid.last at path ⊢
  rcases path with ⟨⟨computed, phased⟩, ⟨reversed, corrected⟩⟩
  rw [Circuit.quantumTime_seq, Circuit.quantumTime_seq, Circuit.quantumTime_seq]
  have first := forward kind computed
  have last := backward kind reversed
  have p := MeasuredUncompute.Recompute.Hybrid.Mask.Allocation.phase_quantumTime_le
    (services := services) (allowAllocation := allowAllocation)
    layout.physical layout.sameWires (layout.words .numerator)
    (.storage layout.results.mask.toCStorageRef) layout.phaseScratch phased
  have n := MeasuredUncompute.Recompute.Hybrid.Mask.Allocation.negative_quantumTime_le
    (services := services) (allowAllocation := allowAllocation)
    layout.physical layout.sameWires (layout.selector kind) (layout.words .work1)
    (layout.selectorSaved kind) (.storage layout.results.mask.toCStorageRef)
    layout.phaseScratch corrected
  omega

variable (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)

lemma controlled_quantumTime_le (mode : Control.Mode)
    (body : Circuit (Control.model services) ctx ctx allowAllocation) (bound : Nat)
    (boundedBody : ∀ path, body.quantumTime path ≤ bound)
    (path : (controlled layout stream width bounded mode body).Path) :
    (controlled layout stream width bounded mode body).quantumTime path ≤
      bound + 2 * Control.transferBound width :=
  (Control.code_quantumTime_le capacity layout.window stream width bounded mode body path).trans
    (Nat.add_le_add_right (boundedBody path.2.1) _)

lemma divisionTail_quantumTime_le (eea phaseBound : Nat)
    (reverseBound : ∀ path, children.reusedBackward.quantumTime path ≤ eea)
    (forward : ∀ kind path, (children.phaseForward kind).quantumTime path ≤ phaseBound)
    (backward : ∀ kind path, (children.phaseReverse kind).quantumTime path ≤ phaseBound)
    (path : (divisionTail layout children stream width bounded).Path) :
    (divisionTail layout children stream width bounded).quantumTime path ≤
      (eea + 2 * Control.transferBound width) + (2 * phaseBound + 4 * capacity + 2) + 3 := by
  unfold divisionTail at path ⊢
  rcases path with ⟨reversed, phased, swapped⟩
  rw [Circuit.quantumTime_seq, Circuit.quantumTime_seq]
  have r := controlled_quantumTime_le layout stream width bounded .temporary
    children.reusedBackward eea reverseBound reversed
  have p := phase_quantumTime_le layout children phaseBound forward backward .division phased
  have s := swap_quantumTime_le layout swapped
  omega

lemma multiplicationTail_quantumTime_le (eea phaseBound : Nat)
    (forwardBound : ∀ path, children.reusedForward.quantumTime path ≤ eea)
    (reverseBound : ∀ path, children.reusedBackward.quantumTime path ≤ eea)
    (forward : ∀ kind path, (children.phaseForward kind).quantumTime path ≤ phaseBound)
    (backward : ∀ kind path, (children.phaseReverse kind).quantumTime path ≤ phaseBound)
    (path : (multiplicationTail layout children stream width bounded).Path) :
    (multiplicationTail layout children stream width bounded).quantumTime path ≤
      2 * (eea + 2 * Control.transferBound width) + (2 * phaseBound + 4 * capacity + 2) + 3 := by
  unfold multiplicationTail at path ⊢
  rcases path with ⟨computed, phased, reversed, swapped⟩
  rw [Circuit.quantumTime_seq, Circuit.quantumTime_seq, Circuit.quantumTime_seq]
  have f := controlled_quantumTime_le layout stream width bounded .normal
    children.reusedForward eea forwardBound computed
  have r := controlled_quantumTime_le layout stream width bounded .normal
    children.reusedBackward eea reverseBound reversed
  have p := phase_quantumTime_le layout children phaseBound forward backward .multiplication phased
  have s := swap_quantumTime_le layout swapped
  omega

lemma code_quantumTime_le (eea saveBound phaseBound : Nat)
    (normalBound : ∀ path, children.normalForward.quantumTime path ≤ eea)
    (forwardBound : ∀ path, children.reusedForward.quantumTime path ≤ eea)
    (reverseBound : ∀ path, children.reusedBackward.quantumTime path ≤ eea)
    (saved : ∀ kind path, (children.save kind).quantumTime path ≤ saveBound)
    (forward : ∀ kind path, (children.phaseForward kind).quantumTime path ≤ phaseBound)
    (backward : ∀ kind path, (children.phaseReverse kind).quantumTime path ≤ phaseBound)
    (kind : Kind) (path : (code layout children stream width bounded kind).Path) :
    (code layout children stream width bounded kind).quantumTime path ≤
      2 * (eea + 2 * Control.transferBound width) + saveBound +
        (2 * phaseBound + 4 * capacity + 2) + 2 + 3 := by
  unfold code at path ⊢
  rcases path with ⟨before, resetPath, after⟩
  rw [Circuit.quantumTime_seq, Circuit.quantumTime_seq]
  have resetBound := reset_quantumTime_le layout resetPath
  cases kind with
  | division =>
      change ((controlled layout stream width bounded .temporary children.normalForward).seq
        (children.save .division)).quantumTime before +
        ((reset (services := services) layout (allowAllocation := allowAllocation)).quantumTime
            resetPath +
          (divisionTail layout children stream width bounded).quantumTime after) ≤ _
      rcases before with ⟨computed, copied⟩
      rw [Circuit.quantumTime_seq]
      have first := controlled_quantumTime_le layout stream width bounded .temporary
        children.normalForward eea normalBound computed
      have save := saved .division copied
      have tail := divisionTail_quantumTime_le layout children stream width bounded
        eea phaseBound reverseBound forward backward after
      omega
  | multiplication =>
      change (children.save .multiplication).quantumTime before +
        ((reset (services := services) layout (allowAllocation := allowAllocation)).quantumTime
            resetPath +
          (multiplicationTail layout children stream width bounded).quantumTime after) ≤ _
      have save := saved .multiplication before
      have tail := multiplicationTail_quantumTime_le layout children stream width bounded
        eea phaseBound forwardBound reverseBound forward backward after
      omega
end
end QuantumResources
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
