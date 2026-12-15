/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control.Resources.Classical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Resources.Classical
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Mask.Resources.Allocation
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Resources
import all QuantumAlg.Core.Execution.Composition.Resources

/-! # Complete actual Call classical work in both arithmetic chronologies -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
namespace ClassicalResources
noncomputable section
open Execution EncodedBit
variable {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {allowAllocation : Bool}
  (layout : Layout encoding capacity ctx) (children : FixedChildren ctx services allowAllocation)

lemma reset_classical_weight
    (path : (reset (services := services) layout (allowAllocation := allowAllocation)).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((reset (services := services) layout (allowAllocation := allowAllocation)).resourcePool
        path) = 1 := by
  unfold reset at path ⊢
  rw [Circuit.resourcePool_embed]
  exact layout.results.directReset_classical_weight _ layout.physical layout.sameWires
    (layout.words .numerator) (wordDistinct layout .numerator) path

lemma swap_classical_weight
    (path : (swap (services := services) layout (allowAllocation := allowAllocation)).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((swap (services := services) layout (allowAllocation := allowAllocation)).resourcePool
        path) = 0 :=
  Control.native_classical_weight capacity layout.window (Swap.windowProgram capacity) path

lemma phase_classical_weight
    (forward : ∀ kind path, ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((children.phaseForward kind).resourcePool path) = 0)
    (backward : ∀ kind path, ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((children.phaseReverse kind).resourcePool path) = 0)
    (kind : Kind) (path : (phase layout children kind).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((phase layout children kind).resourcePool path) = 2 * capacity + 4 := by
  unfold phase MeasuredUncompute.Recompute.Hybrid.code
    MeasuredUncompute.Recompute.Hybrid.first MeasuredUncompute.Recompute.Hybrid.last at path ⊢
  rcases path with ⟨⟨computed, phased⟩, ⟨reversed, corrected⟩⟩
  rw [StoredWordInput.classicalWeight_seq, StoredWordInput.classicalWeight_seq,
    StoredWordInput.classicalWeight_seq]
  dsimp only [Prod.fst, Prod.snd]
  have first := forward kind computed
  have last := backward kind reversed
  have p := MeasuredUncompute.Recompute.Hybrid.Mask.Allocation.phase_classical_weight
    (services := services) (allowAllocation := allowAllocation)
    layout.physical layout.sameWires (layout.words .numerator)
    (.storage layout.results.mask.toCStorageRef) layout.phaseScratch phased
  have n := MeasuredUncompute.Recompute.Hybrid.Mask.Allocation.negative_classical_weight
    (services := services) (allowAllocation := allowAllocation)
    layout.physical layout.sameWires (layout.selector kind) (layout.words .work1)
    (layout.selectorSaved kind) (.storage layout.results.mask.toCStorageRef)
    layout.phaseScratch corrected
  omega

variable (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)

lemma controlled_classical_le (mode : Control.Mode)
    (body : Circuit (Control.model services) ctx ctx allowAllocation) (bound : Nat)
    (boundedBody : ∀ path, ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (body.resourcePool path) ≤ bound)
    (path : (controlled layout stream width bounded mode body).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((controlled layout stream width bounded mode body).resourcePool path) ≤ bound := by
  unfold controlled at path ⊢
  rw [Control.code_classical_weight]
  exact boundedBody path.2.1

lemma divisionTail_classical_le (eea : Nat)
    (reversed : ∀ path, ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (children.reusedBackward.resourcePool path) ≤ eea)
    (forward : ∀ kind path, ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((children.phaseForward kind).resourcePool path) = 0)
    (backward : ∀ kind path, ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((children.phaseReverse kind).resourcePool path) = 0)
    (path : (divisionTail layout children stream width bounded).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((divisionTail layout children stream width bounded).resourcePool path) ≤
        eea + 2 * capacity + 4 := by
  unfold divisionTail at path ⊢
  rcases path with ⟨reverse, phase, swap⟩
  rw [StoredWordInput.classicalWeight_seq, StoredWordInput.classicalWeight_seq]
  dsimp only [Prod.fst, Prod.snd]
  have r := controlled_classical_le layout stream width bounded .temporary
    children.reusedBackward eea reversed reverse
  have p := phase_classical_weight layout children forward backward .division phase
  have s := swap_classical_weight layout swap
  omega

lemma multiplicationTail_classical_le (eea : Nat)
    (computed : ∀ path, ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (children.reusedForward.resourcePool path) ≤ eea)
    (reversed : ∀ path, ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (children.reusedBackward.resourcePool path) ≤ eea)
    (forward : ∀ kind path, ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((children.phaseForward kind).resourcePool path) = 0)
    (backward : ∀ kind path, ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((children.phaseReverse kind).resourcePool path) = 0)
    (path : (multiplicationTail layout children stream width bounded).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((multiplicationTail layout children stream width bounded).resourcePool path) ≤
        2 * eea + 2 * capacity + 4 := by
  unfold multiplicationTail at path ⊢
  rcases path with ⟨compute, phase, reverse, swap⟩
  rw [StoredWordInput.classicalWeight_seq, StoredWordInput.classicalWeight_seq,
    StoredWordInput.classicalWeight_seq]
  dsimp only [Prod.fst, Prod.snd]
  have f := controlled_classical_le layout stream width bounded .normal
    children.reusedForward eea computed compute
  have r := controlled_classical_le layout stream width bounded .normal
    children.reusedBackward eea reversed reverse
  have p := phase_classical_weight layout children forward backward .multiplication phase
  have s := swap_classical_weight layout swap
  omega

lemma code_classical_le (eea : Nat)
    (normal : ∀ path, ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (children.normalForward.resourcePool path) ≤ eea)
    (computed : ∀ path, ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (children.reusedForward.resourcePool path) ≤ eea)
    (reversed : ∀ path, ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (children.reusedBackward.resourcePool path) ≤ eea)
    (saved : ∀ kind path, ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((children.save kind).resourcePool path) = 0)
    (forward : ∀ kind path, ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((children.phaseForward kind).resourcePool path) = 0)
    (backward : ∀ kind path, ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((children.phaseReverse kind).resourcePool path) = 0)
    (kind : Kind) (path : (code layout children stream width bounded kind).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code layout children stream width bounded kind).resourcePool path) ≤
        2 * eea + 2 * capacity + 5 := by
  unfold code at path ⊢
  rcases path with ⟨before, resetPath, after⟩
  rw [StoredWordInput.classicalWeight_seq, StoredWordInput.classicalWeight_seq]
  dsimp only [Prod.fst, Prod.snd]
  have resetBound := reset_classical_weight layout resetPath
  cases kind with
  | division =>
      change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (((controlled layout stream width bounded .temporary children.normalForward).seq
          (children.save .division)).resourcePool before) +
        (ResourcePool.weightedCount Resource.Event.classicalOperationWeight
          ((reset (services := services) layout (allowAllocation := allowAllocation)).resourcePool
            resetPath) +
            ResourcePool.weightedCount Resource.Event.classicalOperationWeight
              ((divisionTail layout children stream width bounded).resourcePool after)) ≤ _
      rcases before with ⟨run, copy⟩
      rw [StoredWordInput.classicalWeight_seq]
      dsimp only [Prod.fst, Prod.snd]
      have first := controlled_classical_le layout stream width bounded .temporary
        children.normalForward eea normal run
      have save := saved .division copy
      have tail := divisionTail_classical_le layout children stream width bounded
        eea reversed forward backward after
      omega
  | multiplication =>
      have save := saved .multiplication before
      have tail := multiplicationTail_classical_le layout children stream width bounded
        eea computed reversed forward backward after
      change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        ((children.save .multiplication).resourcePool before) +
        (ResourcePool.weightedCount Resource.Event.classicalOperationWeight
          ((reset (services := services) layout (allowAllocation := allowAllocation)).resourcePool
            resetPath) +
            ResourcePool.weightedCount Resource.Event.classicalOperationWeight
              ((multiplicationTail layout children stream width bounded).resourcePool after)) ≤ _
      omega
end
end ClassicalResources
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
