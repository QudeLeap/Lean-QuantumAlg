/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Initial.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Following.Inputs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paid.Read.Choice
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Following.Choice
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MaskFamily
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Phase.Stores
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.PreservedDivision
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Store

/-! # Every retained original row survives the measured window at its cursor -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

variable (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register)
  (position : ChronologicalPosition scalarWidth) {History : Type} [historyFinite : Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
  (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
    services Reference state position)

private def measured_window_keeps_cursor_row (row : ChronologicalPosition scalarWidth) :=
  let index := @sparseIndex scalarWidth position
  let bank := leftBank base capacity scalarWidth empty params within odd nontrivial position
  let fit := chronological_window_within index capacity
  let coordinates := chronologicalCutCoordinates capacity position
  let choice := retained_row_choice base capacity scalarWidth empty params within odd
    nontrivial position row
  let ctx := chronologicalPreparedContext base capacity scalarWidth empty
  let total := Nat.add scalarWidth 4
  let rows := Nat.mul 2 (Nat.succ (SmallOrder.Preparation.windowBaseCount scalarWidth))
  let high := index.queryHighRemaining capacity
  let low := index.queryLowWidth capacity
  let proof := @actual_window_keeps_chosen_read params capacity rows high low
    total index.start (windowSourceStart position) (windowSourceLater position) ctx bank fit
    (PairedWindowSource total) coordinates services environment spec Reference History
    historyFinite state clear choice
  PLift.up proof

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
