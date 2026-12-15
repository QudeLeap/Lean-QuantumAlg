/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Following.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Retained.Writes
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.CertProjections
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paired.Certified

/-! # The chronological kernel uses the native paid readback layout -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalAlgorithms.Modular ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_measured_window_blocks retype_raw_fed_aligned_kernel

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register)
  {History : Type} [historyFinite : Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)

private def paired_kernel_paid_readback_projections
    (index : WindowIndex (scalarWidth + 4))
    (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
      services Reference state (positionForWindowIndex index)) :=
  let total := Nat.add scalarWidth 4
  let position := @positionForWindowIndex (Nat.add scalarWidth 4) index
  let numerical := @sparseIndex scalarWidth position
  let bank := leftBank base capacity scalarWidth empty params within odd nontrivial position
  let fit := chronological_window_within numerical capacity
  let coordinates := chronologicalCutCoordinates capacity position
  let ctx := chronologicalPreparedContext base capacity scalarWidth empty
  let outer := RetainedReadoutCtx ctx total
  let rows := Nat.mul 2 (Nat.succ (SmallOrder.Preparation.windowBaseCount scalarWidth))
  let high := numerical.queryHighRemaining capacity
  let low := numerical.queryLowWidth capacity
  let columns := @raw_fed_aligned_projections params capacity rows high low total
    (windowSourceStart position) (windowSourceLater position) outer
  let retained := retainWindowBankData bank total
  let ports := retainedWindowPorts bank total numerical.start fit
  let scratch := retained_readout_scratch ctx total
  let last := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services index
  let same := paired_window_code_at base capacity scalarWidth empty params within odd
    nontrivial services index
  @columns retained ports scratch (PairedWindowSource total) coordinates services environment spec
    Reference History historyFinite state clear last same

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
