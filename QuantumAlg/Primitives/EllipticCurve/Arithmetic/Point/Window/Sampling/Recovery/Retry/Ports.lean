/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule

/-! # The later attempts use the same retained windows, table cells and loaded bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window

private def liftRetainedBank {ctx : RuntimeCtx .quantum} (bank : OwnedBank ctx) :
    (shapes : List CShape) → OwnedBank (RetainedCells.context ctx shapes)
  | [] => bank
  | shape :: tail =>
      let prior := RetainedCells.context ctx tail
      (liftRetainedBank bank tail).underRetained prior.canonicalFreshKey shape
        prior.canonicalFreshKey_fresh

private lemma liftRetainedBank_layout {ctx : RuntimeCtx .quantum} (bank : OwnedBank ctx)
    (shapes : List CShape) : (liftRetainedBank bank shapes).layout.wires = bank.layout.wires := by
  induction shapes with
  | nil => rfl
  | cons shape tail ih => exact ih

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = [])

private abbrev RetryContext :=
  Sampling.verificationContext (chronologicalRetainedContext base capacity scalarWidth empty)
    capacity scalarWidth

private abbrev retryPrefix :=
  chronologicalRetainedContext base capacity scalarWidth empty

private abbrev retryTransport :=
  Sampling.verificationTransport (retryPrefix base capacity scalarWidth empty) capacity scalarWidth

private abbrev retryVerification :=
  Sampling.verificationPorts (retryPrefix base capacity scalarWidth empty) capacity scalarWidth

private abbrev retryPositionsCount := 2 * (scalarWidth + 4) + 1

private def retryPreparedOffset : CWriteRef
    (chronologicalPreparedContext base capacity scalarWidth empty)
    (PointEquality.RawPointShape capacity) :=
  let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
  let caller := SmallOrder.Prefix.post base scalarWidth
  let original := OffsetPoint.Runtime.resultRef caller capacity
  let tables := WindowTables.Outer.sharedShapes capacity (2 * (rows + 1))
  let classical := (RetainedCells.transport
    (OffsetPoint.Runtime.resultCtx caller capacity) tables).liftWrite original
  let transport := Factory.Prepared.transport base capacity scalarWidth rows empty
  transport.liftWrite classical

private lemma retryPreparedOffset_read :
    Factory.Prepared.offsetRead base capacity scalarWidth
      (SmallOrder.Preparation.windowBaseCount scalarWidth) empty =
      .storage (retryPreparedOffset base capacity scalarWidth empty).toCStorageRef := by
  unfold Factory.Prepared.offsetRead SmallOrder.Preparation.offsetRead
    OffsetPoint.Runtime.Preparation.offsetRead retryPreparedOffset
  simp only [ClassicalWorkspace.Transport.liftWrite_input]
  exact ClassicalWorkspace.Transport.liftWrite_input _ _

private def retryRawWrite : CWriteRef (RetryContext base capacity scalarWidth empty)
    (PointEquality.RawPointShape capacity) :=
  let prepared := retryPreparedOffset base capacity scalarWidth empty
  let retained := MeasurementCells.liftWrite 2 prepared (retryPositionsCount scalarWidth)
  (retryTransport base capacity scalarWidth empty).liftWrite retained

private abbrev retryBorrowedInput {shape : CShape} (input : CInputRef base shape) :=
  (retryTransport base capacity scalarWidth empty).liftInput
    (originalRetainedRead base capacity scalarWidth empty input)

private lemma retryRawWrite_is_original_offset :
    (.storage (retryRawWrite base capacity scalarWidth empty).toCStorageRef :
      CInputRef (RetryContext base capacity scalarWidth empty)
        (PointEquality.RawPointShape capacity)) =
      (retryTransport base capacity scalarWidth empty).liftInput
        (MeasurementCells.liftInput 2
          (Factory.Prepared.offsetRead base capacity scalarWidth
            (SmallOrder.Preparation.windowBaseCount scalarWidth) empty)
          (retryPositionsCount scalarWidth)) := by
  rw [retryPreparedOffset_read base capacity scalarWidth empty]
  let prepared := retryPreparedOffset base capacity scalarWidth empty
  let transport := retryTransport base capacity scalarWidth empty
  have allocated := MeasurementCells.liftInput_storage 2 prepared (retryPositionsCount scalarWidth)
  exact ((congrArg transport.liftInput allocated).trans
    (transport.liftWrite_input
      (MeasurementCells.liftWrite 2 prepared (retryPositionsCount scalarWidth)))).symm

private def retryResetResult :
    CWriteRef (RetryContext base capacity scalarWidth empty) (.finite 2) :=
  (retryTransport base capacity scalarWidth empty).liftWrite
    (MeasurementCells.reference (chronologicalPreparedContext base capacity scalarWidth empty) 2
      (retryPositionsCount scalarWidth) 0)

private def retryResult (position : BitPosition (scalarWidth + 4)) :
    CWriteRef (RetryContext base capacity scalarWidth empty) (.finite 2) :=
  (retryTransport base capacity scalarWidth empty).liftWrite
    (roundResults base capacity scalarWidth empty position)

private lemma retryResults_distinct :
    Function.Injective (fun position =>
      (retryResult base capacity scalarWidth empty position).key) := by
  intro left right same
  apply retainedWindowResults_distinct (chronologicalPreparedContext base capacity scalarWidth
    empty) (scalarWidth + 4)
  simpa only [retryResult, ClassicalWorkspace.Transport.liftWrite_key] using same

private def retryOwnedBank : OwnedBank (RetryContext base capacity scalarWidth empty) :=
  liftRetainedBank
    (windowResultBank (Factory.Prepared.bank base capacity scalarWidth
      (SmallOrder.Preparation.windowBaseCount scalarWidth) empty)
      (retryPositionsCount scalarWidth))
    (Sampling.verificationShapes capacity scalarWidth)

private lemma retryOwnedBank_layout :
    (retryOwnedBank base capacity scalarWidth empty).layout.wires =
      (Factory.Prepared.layout capacity).toQuantum.wires := by
  unfold retryOwnedBank
  rw [liftRetainedBank_layout, windowResultBank_layout]
  rfl

private lemma retryContext_wires :
    (retryPrefix base capacity scalarWidth empty).quantumLayout.wires =
      (RetryContext base capacity scalarWidth empty).quantumLayout.wires :=
  (RetainedCells.context_quantumLayout_wires (retryPrefix base capacity scalarWidth empty)
    (Sampling.verificationShapes capacity scalarWidth)).symm

private lemma retryPhysicalWires :
    (Factory.Prepared.layout capacity).toQuantum.wires =
      (RetryContext base capacity scalarWidth empty).quantumLayout.wires :=
  ((Factory.Prepared.sameWires base capacity scalarWidth
      (SmallOrder.Preparation.windowBaseCount scalarWidth) empty).trans
    (windowResultSameWires (chronologicalPreparedContext base capacity scalarWidth empty)
      (retryPositionsCount scalarWidth))).trans (retryContext_wires base capacity scalarWidth empty)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
