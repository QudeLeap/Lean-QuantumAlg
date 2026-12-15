/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Weight.RecordWitness
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Weight.ReserveTransport

/-! # The same source observable accounts for the actual reserved execution -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma transfer_witness_weights {Family Input : Type} {consistent : Family → Prop}
    {effectiveWeight : Family → Input → ℝ} {before after : Input → ℝ}
    (observed : ∃ family, consistent family ∧
      ∀ input, effectiveWeight family input = before input)
    (transport : ∀ input, before input = after input) :
    ∃ family, consistent family ∧ ∀ input, effectiveWeight family input = after input := by
  obtain ⟨family, exactRecord, weight⟩ := observed
  exact ⟨family, exactRecord, fun input => (weight input).trans (transport input)⟩

private def reserved_observation_input {model : ExecutionModel}
    {ctx : RuntimeCtx model.kind} {History : Type} (dimension : ℕ+) (count : Nat)
    (original : Store ctx × (model.HiddenState × History)) :
    Store (MeasurementCells.context ctx dimension count) ×
      (model.HiddenState × (History ×
        (MeasurementCells.allocate (model := model) ctx dimension count).Path)) :=
  (MeasurementCells.pushStore dimension count original.1, (original.2.1,
    (original.2.2, MeasurementCells.reservePath (model := model) ctx dimension count)))

private abbrev sparseResultReserveCount (width : Nat) := Nat.add (Nat.mul 2 (Nat.add width 4)) 1

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]

private def actual_sparse_reserved_source_observation (spec : ModulusSpec capacity)
    (original : Store (chronologicalPreparedContext base capacity scalarWidth empty) ×
      (services.HiddenState × History))
    (basis : (chronologicalPreparedContext base capacity scalarWidth empty).register.Index)
    (event : Store (chronologicalRetainedContext base capacity scalarWidth empty) → Bool) :=
  let prepared := chronologicalPreparedContext base capacity scalarWidth empty
  let count := sparseResultReserveCount scalarWidth
  let retained := reserved_observation_input (model := Call.Control.model services) 2 count
    original
  let lifted := MeasurementCells.basisEquiv prepared 2 count basis
  let windows := sparseLiteralSchedule base capacity scalarWidth empty params within odd
    nontrivial services
  let observed := (actual_sparse_source_observation base capacity scalarWidth empty params
    within odd nontrivial services environment Reference retained lifted event spec).down
  PLift.up (transfer_witness_weights observed
    (reserved_observed_weight 2 count windows environment Reference event original basis))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
