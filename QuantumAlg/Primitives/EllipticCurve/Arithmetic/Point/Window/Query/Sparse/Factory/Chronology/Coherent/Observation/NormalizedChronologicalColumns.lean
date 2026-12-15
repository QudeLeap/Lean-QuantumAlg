/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ChronologicalColumnProof
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Pair.Columns

/-! # Chronological columns have the same operator in the actual test basis -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling

noncomputable section

private def normalize_checked_chronological_column {R : Register}
    (column : ChronologicalColumnProof R) {initial terminal : R.Index} {weight : ℂ}
    (basis : initial = column.initial) (final : column.terminal = terminal)
    (first : column.incoming = 1) (tagged : column.amplitude = weight) :
    PLift (@ColumnPhaseLaw R column.operator initial terminal weight 1 column.outgoing) :=
  @lift_final_column R column.operator initial column.initial column.terminal terminal
    column.incoming column.outgoing column.amplitude weight column.verified basis final first tagged

private abbrev NormalizedColumnIncoming (value : ℂ) : Prop :=
  @Eq ℂ value 1

private def normalized_chronological_columns
    {totalBits : Nat} {ctx : RuntimeCtx .quantum} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel}
    {window : WindowIndex totalBits →
      Circuit (.quantum AlgorithmGate.model .empty operations services) ctx ctx true}
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
      services).Environment) (Reference : Register)
    (step : WindowStepState window Reference)
    (domain : WindowInputDomain totalBits ctx services Reference)
    (outcome : WindowIndex totalBits → Type) (finite : ∀ index, Fintype (outcome index))
    (one : ∀ index (History : Type) [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      domain index History state →
      letI := finite index
      AlignedMeasuredColumn (Outcome := outcome index) state (step index History state))
    (label : List (WindowIndex totalBits) → (ctx.register.prod Reference).Index)
    (phase : List (WindowIndex totalBits) → Store ctx → ℂ)
    (legal : List (WindowIndex totalBits) → Store ctx → Prop)
    (arithmetic : ∀ index, outcome index → ℂ)
    (advance : OneWindowPhase Reference step domain outcome finite one label phase legal
      arithmetic)
    (indices : List (WindowIndex totalBits))
    {initial terminal : (ctx.register.prod Reference).Index}
    (basis : initial = label indices) (final : label [] = terminal)
    {weight : ChronologicalMasks outcome indices → ℂ}
    (tagged : ∀ mask, arithmeticMaskAmplitude arithmetic indices mask = weight mask)
    (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (ready : windowSequenceDomain window Reference step domain indices History state)
    (entry : Store ctx × (services.HiddenState × History))
    (allowed : legal indices entry.1) (first : NormalizedColumnIncoming (phase indices entry.1)) :=
  let columns := chronological_column_proof (window := window) environment Reference step
    domain outcome finite one label phase legal arithmetic advance indices History state ready
    entry
  fun mask =>
    let column := columns mask allowed
    let finish := @normalize_checked_chronological_column _ column initial terminal (weight mask)
    finish basis final first (tagged mask)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
