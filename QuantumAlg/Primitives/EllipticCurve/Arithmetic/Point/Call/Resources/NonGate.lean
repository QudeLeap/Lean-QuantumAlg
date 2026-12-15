/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Resources.Events
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Mask.Resources.NonGate

/-! # Separate the two mask schedules and the direct reset from all native children -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup
open AlgorithmGate (NonGateBound)
open MeasuredUncompute.Recompute.Hybrid

def resetFeedbackPool (services : ClassicalOracleModel) (width : Nat) :
    ResourcePool (Control.model services) :=
  measuredResetWordEnvelope services width +
    (StoredBits.maskReadEnvelope services width + StoredBits.maskReadEnvelope services width)

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {allocate : Bool}
  (layout : Layout encoding capacity ctx) (children : FixedChildren ctx services allocate)

private lemma reset_bound :
    NonGateBound (reset (services := services) layout allocate)
      (measuredResetWordEnvelope services capacity) := by
  unfold reset Reset.Storage.ResultFrame.ownedReset
  apply NonGateBound.embed
  exact NonGateBound.of_pool (layout.results.directReset_pool_le _ layout.physical
    layout.sameWires (layout.words .numerator) (wordDistinct layout .numerator))

private lemma phase_bound (kind : Kind)
    (forward : NonGateBound (children.phaseForward kind) 0)
    (backward : NonGateBound (children.phaseReverse kind) 0) :
    NonGateBound (phase layout children kind)
      (StoredBits.maskReadEnvelope services capacity +
        StoredBits.maskReadEnvelope services capacity) := by
  unfold phase MeasuredUncompute.Recompute.Hybrid.code
    MeasuredUncompute.Recompute.Hybrid.first MeasuredUncompute.Recompute.Hybrid.last
  exact (forward.after_zero (Mask.phase_nonGate _ _ _ _ _)).seq
    (backward.after_zero (Mask.negative_nonGate _ _ _ _ _ _ _))

variable (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)

private lemma controlled_bound (mode : Control.Mode)
    {body : Circuit (Control.model services) ctx ctx allocate}
    {pool : ResourcePool (Control.model services)} (child : NonGateBound body pool) :
    NonGateBound (controlled layout stream width bounded mode body) pool := by
  unfold controlled Control.code Control.native
  exact NonGateBound.after_zero (NonGateBound.pure _) (child.before_zero (NonGateBound.pure _))

/-- A runtime call pays for both EEA runs. A fixed sparse call uses a zero allowance here. -/
lemma code_nonGate_with_inversion (inversion : ResourcePool (Control.model services))
    (normal : NonGateBound children.normalForward inversion)
    (forward : NonGateBound children.reusedForward inversion)
    (reverse : NonGateBound children.reusedBackward inversion)
    (save : ∀ kind, NonGateBound (children.save kind) 0)
    (compute : ∀ kind, NonGateBound (children.phaseForward kind) 0)
    (uncompute : ∀ kind, NonGateBound (children.phaseReverse kind) 0)
    (kind : Kind) :
    NonGateBound (code layout children stream width bounded kind)
      (inversion + (inversion + resetFeedbackPool services capacity)) := by
  have transfer := @controlled_bound _ _ _ _ services allocate layout stream width bounded
  have phases := phase_bound layout children kind (compute kind) (uncompute kind)
  have exchanged : NonGateBound (swap (services := services) layout allocate) 0 :=
    NonGateBound.pure _
  unfold code resetFeedbackPool
  cases kind with
  | division =>
    have first := (transfer .temporary normal).before_zero (save .division)
    have last := (transfer .temporary reverse).seq (phases.before_zero exchanged)
    simpa only [beforeReset, tail, divisionTail, add_comm, add_assoc, add_left_comm] using
      first.seq ((reset_bound layout).seq last)
  | multiplication =>
    have final := (transfer .normal reverse).before_zero exchanged
    have last := (transfer .normal forward).seq (phases.seq final)
    simpa only [beforeReset, tail, multiplicationTail, add_comm, add_assoc, add_left_comm] using
      (save .multiplication).after_zero ((reset_bound layout).seq last)

lemma code_nonGate
    (normal : NonGateBound children.normalForward 0)
    (forward : NonGateBound children.reusedForward 0)
    (reverse : NonGateBound children.reusedBackward 0)
    (save : ∀ kind, NonGateBound (children.save kind) 0)
    (compute : ∀ kind, NonGateBound (children.phaseForward kind) 0)
    (uncompute : ∀ kind, NonGateBound (children.phaseReverse kind) 0)
    (kind : Kind) :
    NonGateBound (code layout children stream width bounded kind)
      (resetFeedbackPool services capacity) := by
  simpa only [zero_add] using code_nonGate_with_inversion layout children stream width bounded
    0 normal forward reverse save compute uncompute kind

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
