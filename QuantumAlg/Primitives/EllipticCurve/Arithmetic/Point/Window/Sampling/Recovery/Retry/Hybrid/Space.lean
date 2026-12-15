/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver.Small.Metrics

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver.Small.Frame

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Output.Transfer.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Core.Execution.Trace.Composition
import all QuantumAlg.Core.Execution.Trace.Bounds
import all QuantumAlg.Core.Execution.Trace.Boundary
import all QuantumAlg.Core.Execution.Classical.Retained.Bounds
import all QuantumAlg.Core.Execution.Measurement.Cells.Bounds
import all QuantumAlg.Core.Base.Accounting.Context

/-! # Live storage through scan allocation, result retention and released transfer -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling Sampling.Recovery

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (services : ClassicalOracleModel)

private lemma scan_bank_space :
    fitsReturnedFrame (scanBank base capacity scalarWidth empty services) := by
  intro path
  let fromCtx := scanContext base capacity scalarWidth
  let intoCtx := chronologicalPreparedContext base capacity scalarWidth empty
  constructor
  · change SpacePool.max fromCtx.residentSpace (SpacePool.max intoCtx.residentSpace 0) ≤ _
    rw [SpacePool.max_zero]
    exact SpacePool.max_le (le_add_of_nonneg_left zero_le) le_rfl
  · change SpacePool.max fromCtx.auxiliarySpace (SpacePool.max intoCtx.auxiliarySpace 0) ≤ _
    rw [SpacePool.max_zero]
    exact SpacePool.max_le (le_add_of_nonneg_left zero_le) le_rfl

private lemma scan_tail_space (path : (scanTail base capacity scalarWidth empty services).Path) :
    let run := scanTail base capacity scalarWidth empty services
    let scratch := SmallOrder.Output.transferSpace .quantum (scalarWidth + 4)
    let returned := finalContext base capacity scalarWidth empty
    run.peakResidentSpace path ≤ scratch + returned.residentSpace ∧
      run.peakAuxiliarySpace path ≤ scratch + returned.auxiliarySpace := by
  let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
  let bank := scanBank base capacity scalarWidth empty services
  let lift := Factory.Prepared.transport base capacity scalarWidth rows empty
  let result := scanOutput base capacity scalarWidth
  exact checked_small_space capacity scalarWidth bank lift result
    (scan_bank_space base capacity scalarWidth empty services) path

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
