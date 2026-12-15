/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Recorded.Sequence

/-! # The recorded sequence operator and Store use the actual selected prefix record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling

noncomputable section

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

private def certified_fed_cons_columns (index : WindowIndex totalBits)
    (rest : List (WindowIndex totalBits)) (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (ready : windowSequenceDomain window Reference step domain (index :: rest) History state) :=
  letI := finite index
  letI := chronologicalMaskFintype finite rest
  let first := one index History state ready.1
  let later := step index History state
  let last := certified_fed_outcome_product (window := window) environment Reference step
    domain outcome
    finite one rest (History × (window index).Path) later ready.2
  fun entry (mask : outcome index × ChronologicalMasks outcome rest) =>
    let op := aligned_record_operator_product first last entry mask
    let recd := aligned_record_actual_output first last entry mask
    (PLift.up op, PLift.up recd)

private def actual_fed_cons_operator_record (index : WindowIndex totalBits)
    (rest : List (WindowIndex totalBits)) (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (ready : windowSequenceDomain window Reference step domain (index :: rest) History state) :=
  certified_fed_cons_columns (window := window) environment Reference step domain outcome finite
    one index rest History state ready

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
