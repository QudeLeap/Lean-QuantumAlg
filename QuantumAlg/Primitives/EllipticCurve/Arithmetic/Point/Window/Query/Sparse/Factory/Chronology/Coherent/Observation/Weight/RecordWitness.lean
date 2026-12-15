/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Preparation.FullRange
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Weight.ActualWitness
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Weight.Alignment

/-! # The exact input record and all original support equations fix the same sparse observation -/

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

variable
  (record : Store (chronologicalRetainedContext base capacity scalarWidth empty) ×
    (services.HiddenState × History))
  (basis : (chronologicalRetainedContext base capacity scalarWidth empty).register.Index)
  (event : Store (chronologicalRetainedContext base capacity scalarWidth empty) → Bool)

private def sparse_source_witness_at_record :=
  let prove := (sparse_source_witness_at_schedule base capacity scalarWidth empty params within
    odd nontrivial services environment Reference (History := History)).down
  PLift.up (prove record basis event (fullRangePairedState (Nat.add scalarWidth 4))
    (fun reference => pairedZeroRecord (scalarWidth := scalarWidth) record basis reference))

private def sparse_source_witness_after_alignment :=
  let prove := (sparse_source_witness_at_record base capacity scalarWidth empty params within
    odd nontrivial services environment Reference record basis event).down
  let back := actual_window_list_source_pullback base capacity scalarWidth empty params within
    odd nontrivial services environment Reference (schedule (Nat.add scalarWidth 4)) History
  PLift.up (prove back (fun reference =>
    sparse_fed_prepared_record base capacity scalarWidth empty params within odd nontrivial
      services environment Reference record basis reference))

private def actual_sparse_source_observation (spec : ModulusSpec capacity) :=
  let prove := (sparse_source_witness_after_alignment base capacity scalarWidth empty params within
    odd nontrivial services environment Reference record basis event).down
  let natural := actual_window_list_reference_trace base capacity scalarWidth empty params within
    odd nontrivial services environment spec (schedule (Nat.add scalarWidth 4))
  PLift.up (prove natural (fun reference =>
    paired_zero_record_restriction (scalarWidth := scalarWidth) record basis reference))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
