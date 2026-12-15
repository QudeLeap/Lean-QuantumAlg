/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation

/-! # Returning to the original runtime bank through all checked results -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables.Query

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Sampling Arithmetic.Point.Window.Sampling.Recovery
open Arithmetic.Point.Window.Query.Sparse.Source

private def RuntimeWindowBank.reserveOne {ctx : RuntimeCtx .quantum} {w n : Nat}
    (bank : RuntimeWindowBank ctx w n) (shape : CShape) :
    RuntimeWindowBank (ctx.addRetained ctx.canonicalFreshKey shape ctx.canonicalFreshKey_fresh)
      w n :=
  let key := ctx.canonicalFreshKey
  let fresh := ctx.canonicalFreshKey_fresh
  let lift : ClassicalWorkspace.Transport ctx (ctx.addRetained key shape fresh) :=
    { liftStorage := fun ref => ref.underRetained key shape fresh
      liftStorage_key := fun _ => rfl
      liftStorage_role := fun _ => rfl }
  { same := bank.same
    bank := bank.bank.underRetained key shape fresh
    sameBank := bank.sameBank
    positions := bank.positions
    placement := bank.placement
    frame := bank.frame.transport lift
    source := lift.liftInput bank.source }

private def RuntimeWindowBank.reserveChecks {ctx : RuntimeCtx .quantum} {w n : Nat}
    (bank : RuntimeWindowBank ctx w n) :
    (shapes : List CShape) → RuntimeWindowBank (RetainedCells.context ctx shapes) w n
  | [] => bank
  | shape :: rest => (bank.reserveChecks rest).reserveOne shape

variable (base : RuntimeCtx .quantum) (w scalarWidth : Nat) (empty : base.quantumWires = [])
  (services : ClassicalOracleModel) (input : CInputRef base (Input.shape w scalarWidth))

private abbrev CheckedContext :=
  retainedAttempts (PreparedContext base w scalarWidth empty) w scalarWidth

private abbrev checkedTransport :=
  verificationTransport (ScheduledContext base w scalarWidth empty) w scalarWidth

private abbrev checkedPorts :=
  verificationPorts (ScheduledContext base w scalarWidth empty) w scalarWidth

private abbrev checkedBank :=
  let physical := runtimePreparedBank base w scalarWidth (rows scalarWidth) empty input
  let retained := physical.withResults (scheduleResultCount (scalarWidth + 4))
  retained.reserveChecks (verificationShapes w scalarWidth)

private def checkedReset :
    CWriteRef (CheckedContext base w scalarWidth empty) (.finite 2) :=
  (checkedTransport base w scalarWidth empty).liftWrite
    (scheduledResetPort (PreparedContext base w scalarWidth empty) (scalarWidth + 4))

private def checkedResult (position : FourierPosition (scalarWidth + 4)) :
    CWriteRef (CheckedContext base w scalarWidth empty) (.finite 2) :=
  (checkedTransport base w scalarWidth empty).liftWrite
    (retainedWindowResults (PreparedContext base w scalarWidth empty)
      (scalarWidth + 4) position)

private lemma checked_results_distinct :
    Function.Injective fun position =>
      (checkedResult base w scalarWidth empty position).key := by
  intro left right same
  apply retainedWindowResults_distinct (PreparedContext base w scalarWidth empty)
    (scalarWidth + 4)
  simpa only [checkedResult, ClassicalWorkspace.Transport.liftWrite_key] using same

private abbrev checkedBorrowed :=
  let first := originalInput base w scalarWidth (rows scalarWidth) empty input
  let retained := MeasurementCells.liftInput 2 first (scheduleResultCount (scalarWidth + 4))
  (checkedTransport base w scalarWidth empty).liftInput retained

private def checkedOffset :
    CWriteRef (CheckedContext base w scalarWidth empty) (PointEquality.RawPointShape w) :=
  let caller := SmallOrder.Prefix.post base scalarWidth
  let original := OffsetPoint.Runtime.resultRef caller w
  let tables := WindowTables.Outer.sharedShapes w (2 * (rows scalarWidth + 1))
  let classical := (RetainedCells.transport
    (OffsetPoint.Runtime.resultCtx caller w) tables).liftWrite original
  let prepared := (transport base w scalarWidth (rows scalarWidth) empty).liftWrite classical
  let retained := MeasurementCells.liftWrite 2 prepared (scheduleResultCount (scalarWidth + 4))
  (checkedTransport base w scalarWidth empty).liftWrite retained

end

end Factory.Prepared.Tables.Query
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
