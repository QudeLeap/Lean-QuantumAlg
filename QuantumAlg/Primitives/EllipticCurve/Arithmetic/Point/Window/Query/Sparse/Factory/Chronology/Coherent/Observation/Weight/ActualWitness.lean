/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Weight.PairedWitness
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Weight.Alignment

/-! # The exact window code and adapted run share the same source-witness shape -/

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
  (Reference : Register) {History : Type} [Fintype History]

private def sparse_source_witness_at_window :=
  let prove := (paired_source_observation
    (ctx := chronologicalRetainedContext base capacity scalarWidth empty) (services := services)
    (Nat.add scalarWidth 4) Reference (History := History)).down
  PLift.up (prove (pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services) environment)

private def sparse_source_witness_at_schedule :=
  let prove := (sparse_source_witness_at_window base capacity scalarWidth empty params within
    odd nontrivial services environment Reference (History := History)).down
  PLift.up (prove (pairedFedWindow base capacity scalarWidth empty params within odd nontrivial
    services environment Reference) (schedule (Nat.add scalarWidth 4)))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
