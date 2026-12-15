/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Quantum.Support
import all QuantumAlg.Core.Execution.Measurement.Cells.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.QueryShape
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.First

/-! # The original paid first-window state enters the actual retained reset -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.PreparedReset

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Window.Source

noncomputable section

private lemma retained_placed_basis {ctx : RuntimeCtx .quantum} {capacity : Nat}
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (count : Nat) (raw : Raw capacity) :
    MeasurementCells.basisEquiv ctx 2 count
      (Initialization.Stored.basis (QubitLayout.canonical _) same raw) =
      Initialization.Stored.basis (QubitLayout.canonical _)
        (same.trans (windowResultSameWires ctx count)) raw := by
  induction count with
  | zero => rfl
  | succ _ ih => exact ih

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private abbrev baseCount := SmallOrder.Preparation.windowBaseCount scalarWidth
private abbrev preparedCtx :=
  Window.Factory.Prepared.context base capacity scalarWidth (baseCount scalarWidth) empty
private abbrev cells := 2 * (scalarWidth + 4) + 1

private def firstBank :=
  Sequence.firstBankProgramData base capacity scalarWidth empty params within odd nontrivial

private def firstRetainedBank :=
  retainWindowBankData (firstBank base capacity scalarWidth empty params within odd nontrivial)
    (scalarWidth + 4)

private def firstOffset : CInputRef (preparedCtx base capacity scalarWidth empty)
    (PointEquality.RawPointShape capacity) :=
  Window.Factory.Prepared.offsetRead base capacity scalarWidth (baseCount scalarWidth) empty

private def firstRetainedOffset :=
  MeasurementCells.liftInput 2 (firstOffset base capacity scalarWidth empty) (cells scalarWidth)

private lemma queryWindow_within {totalBits : Nat} (index : Sampling.WindowIndex totalBits)
    (capacity : Nat) :
    Nat.le (Nat.add index.start
      (Nat.add (Nat.add (index.queryHighRemaining capacity) (index.queryLowWidth capacity)) 1))
      totalBits :=
  (congrArg (fun width : Nat => Nat.le (Nat.add index.start (Nat.add width 1)) totalBits)
    (index.queryAddressWidth capacity)).mpr index.within

private lemma first_window_within :
    let index := originalFirstIndex scalarWidth
    Nat.le (Nat.add index.start
      (Nat.add (Nat.add (index.queryHighRemaining capacity) (index.queryLowWidth capacity)) 1))
      (scalarWidth + 4) :=
  queryWindow_within (originalFirstIndex scalarWidth) capacity

variable (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape capacity scalarWidth))
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))

private def paidPreparedState :=
  (Window.Factory.Prepared.code base capacity scalarWidth (baseCount scalarWidth) empty
    services input).execute environment Reference state

private def paidRetainedState :=
  (MeasurementCells.allocate (model := Call.Control.model services)
    (preparedCtx base capacity scalarWidth empty) 2 (cells scalarWidth)).execute
      environment Reference (paidPreparedState base capacity scalarWidth empty services input
        environment Reference state)

private abbrev MatchesPaidStore :=
  OriginalStoreReads (model := Call.Control.model services)
    (paidPreparedState base capacity scalarWidth empty services input environment Reference state)
    (cells scalarWidth)

private lemma paid_retained_offset_support :
    OffsetSupport (firstRetainedBank base capacity scalarWidth empty params within odd nontrivial)
      (firstRetainedOffset base capacity scalarWidth empty)
      (MatchesPaidStore base capacity scalarWidth empty services input environment Reference state)
      (paidRetainedState base capacity scalarWidth empty services input environment Reference
        state) := by
  let ctx := preparedCtx base capacity scalarWidth empty
  let count := cells scalarWidth
  let original := paidPreparedState base capacity scalarWidth empty services input
    environment Reference state
  let bank := firstRetainedBank base capacity scalarWidth empty params within odd nontrivial
  let layout := QubitLayout.canonical (encoding capacity).width
  let wires := Window.Factory.Prepared.sameWires base capacity scalarWidth
    (baseCount scalarWidth) empty
  let label := fun value => Initialization.Stored.basis layout wires (originalOffsetBlank value)
  let placed := fun value => Initialization.Stored.basis layout bank.same
    (originalOffsetBlank value)
  have geometry (value : (PointEquality.RawPointShape capacity).Value) :
      MeasurementCells.basisEquiv ctx 2 count (label value) = placed value :=
    retained_placed_basis wires count (originalOffsetBlank value)
  have supported := factory_observed_blank_support base capacity scalarWidth
    (baseCount scalarWidth) empty services input environment Reference state wires
  exact allocated_observed_basis_support (model := Call.Control.model services) original count
    (firstOffset base capacity scalarWidth empty) label placed geometry supported environment

end

end Query.Sparse.Source.PreparedReset
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
