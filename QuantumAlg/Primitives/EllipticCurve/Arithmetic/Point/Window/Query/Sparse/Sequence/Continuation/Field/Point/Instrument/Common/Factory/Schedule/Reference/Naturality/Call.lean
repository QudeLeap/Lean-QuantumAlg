/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Quantum
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.Hybrid
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.OwnedReset
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Code

/-! # Reference naturality of the actual shared measured arithmetic call

Both actual call kinds retain their original coherent controls, owned direct
measurement reset, fixed fresh reverse, full paid mask schedules and native
swap. Generic child laws are supplied by each actual backend internally
[dW19, qcnotes.tex:5381,5405,5409,5420].
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call

noncomputable section

open Execution EncodedBit

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {allowAllocation : Bool}

/-- Both actual control transfers retain their true native Unit paths around the same child. -/
private lemma Control.code_reference_natural (capacity : Nat) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (placement : Control.Placement capacity ctx)
    (mode : Control.Mode) (body : Circuit (Control.model services) ctx ctx allowAllocation)
    (environment : (Control.model services).Environment)
    (natural : ReferenceNatural body environment) :
    ReferenceNatural (Control.code capacity stream width bounded placement mode body)
      environment := by
  unfold Control.code
  exact (unitary_reference_natural
    (Control.placed capacity placement (Control.before capacity stream width bounded mode))
    environment).seq
      (natural.seq (unitary_reference_natural
        (Control.placed capacity placement (Control.after capacity stream width bounded mode))
        environment))

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}

/-- The original identity embed keeps the same actual owned-reset paths for either permission. -/
private lemma reset_reference_natural (layout : Layout encoding capacity ctx)
    (environment : (Control.model services).Environment) :
    ReferenceNatural (reset layout (allowAllocation := allowAllocation)) environment := by
  intro Reference operator History _ state
  unfold reset
  rw [Circuit.execute_identity_embed, Circuit.execute_identity_embed]
  exact layout.results.ownedReset_reference_natural layout.bank layout.physical layout.sameWires
    (layout.words .numerator) (wordDistinct layout .numerator)
    layout.resultPositions layout.resultPlacement environment Reference operator state

/-- Actual backend covariance composes along each original measured division/multiply call. -/
private lemma code_reference_natural (layout : Layout encoding capacity ctx)
    (children : FixedChildren ctx services allowAllocation)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (kind : Kind)
    (environment : (Control.model services).Environment)
    (normalNatural : ReferenceNatural children.normalForward environment)
    (forwardNatural : ReferenceNatural children.reusedForward environment)
    (backwardNatural : ReferenceNatural children.reusedBackward environment)
    (saveNatural : ∀ selected, ReferenceNatural (children.save selected) environment)
    (phaseForwardNatural : ∀ selected,
      ReferenceNatural (children.phaseForward selected) environment)
    (phaseReverseNatural : ∀ selected,
      ReferenceNatural (children.phaseReverse selected) environment) :
    ReferenceNatural (code layout children stream width bounded kind) environment := by
  have phaseNatural (selected : Kind) :
      ReferenceNatural (phase layout children selected) environment :=
    MeasuredUncompute.Recompute.Hybrid.code_reference_natural layout.physical layout.sameWires
      (layout.words .numerator) (layout.selector selected) (layout.words .work1)
      (layout.selectorSaved selected) (.storage layout.results.mask.toCStorageRef)
      layout.phaseScratch (children.phaseForward selected) (children.phaseReverse selected)
      environment (phaseForwardNatural selected) (phaseReverseNatural selected)
  have swapNatural : ReferenceNatural
      (swap (services := services) layout (allowAllocation := allowAllocation)) environment :=
    unitary_reference_natural
      (Control.placed capacity layout.window (Swap.windowProgram capacity)) environment
  have controlledNatural (mode : Control.Mode)
      (body : Circuit (Control.model services) ctx ctx allowAllocation)
      (natural : ReferenceNatural body environment) :
      ReferenceNatural (controlled layout stream width bounded mode body) environment :=
    Control.code_reference_natural capacity stream width bounded layout.window mode body
      environment natural
  cases kind with
  | division =>
      unfold code beforeReset tail divisionTail
      exact ((controlledNatural .temporary children.normalForward normalNatural).seq
        (saveNatural .division)).seq
          ((reset_reference_natural layout environment).seq
            ((controlledNatural .temporary children.reusedBackward backwardNatural).seq
              ((phaseNatural .division).seq swapNatural)))
  | multiplication =>
      unfold code beforeReset tail multiplicationTail
      exact (saveNatural .multiplication).seq
        ((reset_reference_natural layout environment).seq
          ((controlledNatural .normal children.reusedForward forwardNatural).seq
            ((phaseNatural .multiplication).seq
              ((controlledNatural .normal children.reusedBackward backwardNatural).seq
                swapNatural))))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
