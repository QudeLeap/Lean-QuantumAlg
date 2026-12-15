/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.PhaseFold

/-! # Each chronological proof records the actual operator, basis and phase fields -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling

noncomputable section

private structure ChronologicalColumnProof (R : Register) where
  operator : HilbertOperator R
  initial : R.Index
  terminal : R.Index
  amplitude : ℂ
  incoming : ℂ
  outgoing : ℂ
  verified : ColumnPhaseLaw operator initial terminal amplitude incoming outgoing

variable {totalBits : Nat} {ctx : RuntimeCtx .quantum} {operations : ClassicalOpModel}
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

private def chronological_column_proof
    (advance : OneWindowPhase Reference step domain outcome finite one label phase legal
      arithmetic)
    (indices : List (WindowIndex totalBits)) (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (ready : windowSequenceDomain window Reference step domain indices History state)
    (entry : Store ctx × (services.HiddenState × History))
    (mask : ChronologicalMasks outcome indices) (allowed : legal indices entry.1) :
    ChronologicalColumnProof (ctx.register.prod Reference) :=
  letI := chronologicalMaskFintype finite indices
  let whole := certified_fed_outcome_product (window := window) environment Reference step
    domain outcome finite one indices History state ready
  let proof := actual_fed_column_phase (window := window) environment Reference step domain outcome
    finite one label phase legal arithmetic advance indices
  let saved := (whole.kernel.record entry mask).1
  @ChronologicalColumnProof.mk (ctx.register.prod Reference) (whole.kernel.operator entry mask)
    (label indices) (label []) (arithmeticMaskAmplitude arithmetic indices mask)
    (phase indices entry.1) (phase [] saved) (proof History state ready entry mask allowed)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
