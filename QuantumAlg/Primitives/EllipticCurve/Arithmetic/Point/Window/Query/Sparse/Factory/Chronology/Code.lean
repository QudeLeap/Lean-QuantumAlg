/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.First
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Common

/-! # Every original sparse row uses the same retained classical workspace -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Query.Sparse.Sequence QuantumFourierTransform.Semiclassical.Window Window.Source

noncomputable section

/-- Exact reset/common-bank/readout syntax. All paths and retained result cells remain real. -/
private def retainedWindowBlock {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth ctx)
    (totalBits start : Nat) (within : start + (highRemaining + lowWidth + 1) ≤ totalBits)
    (services : ClassicalOracleModel) :
    Circuit (Call.Control.model services)
      (MeasurementCells.context ctx 2 (2 * totalBits + 1))
      (MeasurementCells.context ctx 2 (2 * totalBits + 1)) :=
  (retainedWindowReset data totalBits start within services).seq
    (((retainWindowBankData data totalBits).commonCode services).seq
      (QuantumFourierTransform.Semiclassical.Window.liftedInverse
        (retainedWindowPorts data totalBits start within)))

private lemma chronological_window_within {totalBits : Nat} (index : Sampling.WindowIndex totalBits)
    (capacity : Nat) :
    index.start + (index.queryHighRemaining capacity + index.queryLowWidth capacity + 1) ≤
      totalBits := by
  rw [index.queryAddressWidth]
  exact index.within

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private abbrev chronologicalPreparedContext :=
  Factory.Prepared.context base capacity scalarWidth
    (SmallOrder.Preparation.windowBaseCount scalarWidth) empty

private abbrev chronologicalRetainedContext :=
  MeasurementCells.context (chronologicalPreparedContext base capacity scalarWidth empty)
    2 (2 * (scalarWidth + 4) + 1)

private def chronologicalBankProgramData (index : Sampling.WindowIndex (scalarWidth + 4)) :=
  let count := SmallOrder.Preparation.windowBaseCount scalarWidth
  let bank := Factory.Prepared.bank base capacity scalarWidth count empty
  let same := Factory.Prepared.sameWires base capacity scalarWidth count empty
  bankScopeProgramData
    (highRemaining := index.queryHighRemaining capacity) (lowWidth := index.queryLowWidth capacity)
    within odd nontrivial same bank same
    (Factory.Prepared.tableFrame base capacity scalarWidth count empty)
    (originalWindowTableRow index) index.stream (index.queryAddressBound capacity)
    (index.queryUnary_fits capacity (Call.Phase.Enable.capacity_pos params within))

private lemma chronological_bank_first :
    chronologicalBankProgramData base capacity scalarWidth empty params within odd nontrivial
      (originalFirstIndex scalarWidth) =
      firstBankProgramData base capacity scalarWidth empty params within odd nontrivial := rfl

private def chronologicalWindowCode (services : ClassicalOracleModel)
    (index : Sampling.WindowIndex (scalarWidth + 4)) :
    Circuit (Call.Control.model services)
      (chronologicalRetainedContext base capacity scalarWidth empty)
      (chronologicalRetainedContext base capacity scalarWidth empty) :=
  retainedWindowBlock
    (chronologicalBankProgramData base capacity scalarWidth empty params within odd
      nontrivial index)
    (scalarWidth + 4) index.start (chronological_window_within index capacity) services

variable (index : Sampling.WindowIndex (scalarWidth + 4))

private abbrev chronologicalRetainedBank :=
  retainWindowBankData
    (chronologicalBankProgramData base capacity scalarWidth empty params within odd
      nontrivial index)
    (scalarWidth + 4)

private abbrev chronologicalPorts :=
  retainedWindowPorts
    (chronologicalBankProgramData base capacity scalarWidth empty params within odd
      nontrivial index)
    (scalarWidth + 4) index.start (chronological_window_within index capacity)

private abbrev chronologicalScratch :=
  MeasurementCells.reference (chronologicalPreparedContext base capacity scalarWidth empty)
    2 (2 * (scalarWidth + 4) + 1) 0

variable (services : ClassicalOracleModel)

private abbrev chronologicalReset :=
  actualWindowResetCode
    (chronologicalPorts base capacity scalarWidth empty params within odd nontrivial index)
    (chronologicalScratch base capacity scalarWidth empty) services

private abbrev chronologicalInverse :=
  liftedInverse (operations := BitWord.model) (services := services) (allowAllocation := true)
    (chronologicalPorts base capacity scalarWidth empty params within odd nontrivial index)

private abbrev chronologicalBankCode :=
  (chronologicalRetainedBank base capacity scalarWidth empty params within odd nontrivial
    index).commonCode services

private lemma chronological_window_syntax :
    chronologicalWindowCode base capacity scalarWidth empty params within odd nontrivial
      services index =
      (chronologicalReset base capacity scalarWidth empty params within odd nontrivial index
        services).seq
        ((chronologicalBankCode base capacity scalarWidth empty params within odd nontrivial index
          services).seq (chronologicalInverse base capacity scalarWidth empty params within odd
            nontrivial index services)) := rfl

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
