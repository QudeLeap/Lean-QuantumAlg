/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Measured.Trace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Aligned.Product
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.CoordinateSchedule

/-! # Exact mask and retained result families at the scheduled write interface -/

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

private def SparseOneWindowWrite : Prop :=
  let ctx := chronologicalRetainedContext base capacity scalarWidth empty
  let ref := PairedExecutionReference scalarWidth Reference
  let total := Nat.add scalarWidth 4
  let window := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services
  let step := pairedFedWindow base capacity scalarWidth empty params within odd nontrivial
    services environment Reference
  let domain := pairedWindowClearDomain base capacity scalarWidth empty params within odd
    nontrivial services Reference
  let arithmetic := PairedArithmeticOutcome base capacity scalarWidth empty params within odd
    nontrivial services
  let width := pairedActualReadoutWidth capacity scalarWidth
  let finite := pairedMeasuredOutcomeFinite base capacity scalarWidth empty params within odd
    nontrivial services
  let one := sparse_certified_fed_step base capacity scalarWidth empty params within odd
    nontrivial services environment spec Reference
  let results := retainedWindowResults
    (chronologicalPreparedContext base capacity scalarWidth empty) (scalarWidth + 4)
  @OneWindowWriteTrace total ctx BitWord.model services window ref step domain arithmetic width
    finite one (scheduledActualResult capacity) results

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
