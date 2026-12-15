/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.QueryShape
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule

/-! # Runtime queries over one allocated coordinate bank and the original signed schedule -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables.Query

noncomputable section

open Execution ClassicalWorkspace EncodedBit
open ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Source

private def runtimeResultTransport {ctx : RuntimeCtx .quantum}
    (key : StorageKey) (fresh : key ∉ ctx.keys) :
    Transport ctx (ctx.addRetained key (.finite 2) fresh) :=
  {
    liftStorage := fun ref => ref.underRetained key (.finite 2) fresh
    liftStorage_key := fun _ => rfl
    liftStorage_role := fun _ => rfl }

private def RuntimeWindowBank.underResult {ctx : RuntimeCtx .quantum} {w rows : Nat}
    (bank : RuntimeWindowBank ctx w rows) (key : StorageKey) (fresh : key ∉ ctx.keys) :
    RuntimeWindowBank (ctx.addRetained key (.finite 2) fresh) w rows :=
  let lift := runtimeResultTransport key fresh
  { same := bank.same
    bank := bank.bank.underRetained key (.finite 2) fresh
    sameBank := bank.sameBank
    positions := bank.positions
    placement := bank.placement
    frame := bank.frame.transport lift
    source := lift.liftInput bank.source }

private def RuntimeWindowBank.withResults {ctx : RuntimeCtx .quantum} {w rows : Nat}
    (bank : RuntimeWindowBank ctx w rows) :
    (count : Nat) → RuntimeWindowBank (MeasurementCells.context ctx 2 count) w rows
  | 0 => bank
  | count + 1 =>
      let prior := MeasurementCells.context ctx 2 count
      (bank.withResults count).underResult prior.canonicalFreshKey prior.canonicalFreshKey_fresh

private abbrev rows (scalarWidth : Nat) := SmallOrder.Preparation.windowBaseCount scalarWidth

private abbrev scheduleResultCount (total : Nat) : Nat := Nat.succ (Nat.mul 2 total)

private abbrev WindowResultContext (ctx : RuntimeCtx .quantum) (total : Nat) :=
  MeasurementCells.context ctx 2 (scheduleResultCount total)

private abbrev PreparedContext (base : RuntimeCtx .quantum) (w scalarWidth : Nat)
    (empty : base.quantumWires = []) :=
  Factory.Prepared.context base w scalarWidth (rows scalarWidth) empty

private abbrev ScheduledContext (base : RuntimeCtx .quantum) (w scalarWidth : Nat)
    (empty : base.quantumWires = []) :=
  WindowResultContext (PreparedContext base w scalarWidth empty) (scalarWidth + 4)

private lemma scheduled_window_within {totalBits : Nat}
    (index : Arithmetic.Point.Window.Sampling.WindowIndex totalBits) (w : Nat) :
    index.start + (index.queryHighRemaining w + index.queryLowWidth w + 1) ≤ totalBits := by
  rw [index.queryAddressWidth w]
  exact index.within

private def scheduledResetPort (ctx : RuntimeCtx .quantum) (total : Nat) :
    CWriteRef (WindowResultContext ctx total) (.finite 2) :=
  let earlier := MeasurementCells.context ctx 2 (Nat.mul 2 total)
  CWriteRef.retainedHead earlier earlier.canonicalFreshKey (.finite 2)
    earlier.canonicalFreshKey_fresh

private def runtimeWindowAtIndexIn {ctx : RuntimeCtx .quantum} {w rowCount total : Nat}
    (bank : RuntimeWindowBank ctx w rowCount) (positive : 0 < w)
    (services : ClassicalOracleModel) (row : Fin rowCount)
    (outcomes : FourierPosition total → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective fun position => (outcomes position).key)
    (reset : CWriteRef ctx (.finite 2))
    (index : Arithmetic.Point.Window.Sampling.WindowIndex total) :
    Circuit (StoredWordInput.model services) ctx ctx :=
  runtimeWindowCode (ctx := ctx) (w := w) (rows := rowCount) (total := total)
    (high := index.queryHighRemaining w) (low := index.queryLowWidth w)
    bank services row index.stream index.start (index.queryAddressBound w)
    (index.queryUnary_fits w positive) (scheduled_window_within index w) outcomes distinct reset

private def runtimeWindowAtIndex {ctx : RuntimeCtx .quantum} {w rowCount total : Nat}
    (bank : RuntimeWindowBank ctx w rowCount) (positive : 0 < w)
    (services : ClassicalOracleModel) (row : Fin rowCount)
    (index : Arithmetic.Point.Window.Sampling.WindowIndex total) :
    Circuit (StoredWordInput.model services) (WindowResultContext ctx total)
      (WindowResultContext ctx total) :=
  @runtimeWindowAtIndexIn (WindowResultContext ctx total) w rowCount total
    (@RuntimeWindowBank.withResults ctx w rowCount bank (scheduleResultCount total))
    positive services row
    (retainedWindowResults ctx total) (retainedWindowResults_distinct ctx total)
    (scheduledResetPort ctx total) index

/-- Every index reuses the same original Window bank and only the current table row. -/
private def runtimeScheduledWindow
    (base : RuntimeCtx .quantum) (w scalarWidth : Nat) (positive : 0 < w)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape w scalarWidth))
    (index : Arithmetic.Point.Window.Sampling.WindowIndex (scalarWidth + 4)) :
    Circuit (StoredWordInput.model services) (ScheduledContext base w scalarWidth empty)
      (ScheduledContext base w scalarWidth empty) :=
  runtimeWindowAtIndex (ctx := PreparedContext base w scalarWidth empty)
    (w := w) (rowCount := 2 * (rows scalarWidth + 1)) (total := scalarWidth + 4)
    (runtimePreparedBank base w scalarWidth (rows scalarWidth) empty input) positive services
    (Arithmetic.Point.Window.Source.originalWindowTableRow (scalarWidth := scalarWidth) index) index

end

end Factory.Prepared.Tables.Query
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
