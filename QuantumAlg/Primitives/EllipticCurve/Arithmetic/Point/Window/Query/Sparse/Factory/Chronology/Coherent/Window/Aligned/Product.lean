/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paired.Certified
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MaskFamily
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Recorded.Sequence

/-! # The exact finite sparse outcomes compose the existing actual two-stream execution -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register)

private def pairedWindowClearDomain :
    WindowInputDomain (scalarWidth + 4) (chronologicalRetainedContext base capacity scalarWidth
      empty) services (PairedExecutionReference scalarWidth Reference) :=
  fun index _ _ state => PairedWindowClearAt base capacity scalarWidth empty params within odd
    nontrivial services Reference state (positionForWindowIndex index)

private def sparse_certified_fed_step (index : WindowIndex (scalarWidth + 4))
    (History : Type) [Fintype History]
    (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
    (ready : pairedWindowClearDomain base capacity scalarWidth empty params within odd
      nontrivial services Reference index History state) :
    let mask := PairedMeasuredOutcome base capacity scalarWidth empty params within odd
      nontrivial services index
    letI := pairedMeasuredOutcomeFinite base capacity scalarWidth empty params within odd
      nontrivial services index
    let output := pairedFedWindow base capacity scalarWidth empty params within odd nontrivial
      services environment Reference index History state
    AlignedMeasuredColumn (Outcome := mask) state output :=
  certified_paired_window_kernel base capacity scalarWidth empty params within odd nontrivial
    services environment spec Reference state index ready

private def sparse_certified_fed_product (indices : List (WindowIndex (scalarWidth + 4))) :=
  let window := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services
  let step := pairedFedWindow base capacity scalarWidth empty params within odd nontrivial
    services environment Reference
  let legal := pairedWindowClearDomain base capacity scalarWidth empty params within odd
    nontrivial services Reference
  let mask := PairedMeasuredOutcome base capacity scalarWidth empty params within odd nontrivial
    services
  let finite := pairedMeasuredOutcomeFinite base capacity scalarWidth empty params within odd
    nontrivial services
  let one := sparse_certified_fed_step base capacity scalarWidth empty params within odd
    nontrivial services environment spec Reference
  certified_fed_outcome_product (window := window) environment
    (PairedExecutionReference scalarWidth Reference) step legal mask finite one indices

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
