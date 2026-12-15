/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Recorded.Sequence.Laws

/-! # The complete record associator preserves the actual returned Store -/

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

private lemma sequence_store_agreement {C Hidden History First Last : Type}
    {returned : C × (Hidden × (History × (First × Last)))}
    {last : C × (Hidden × ((History × First) × Last))}
    (same : returned = sequenceReturnMap last) : returned.1 = last.1 :=
  congrArg Prod.fst same

private def actual_fed_cons_store_law {Value : Type} (observe : Store ctx → Value)
    (index : WindowIndex totalBits)
    (rest : List (WindowIndex totalBits)) (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (ready : windowSequenceDomain window Reference step domain (index :: rest) History state) :=
  let seen := actual_fed_cons_operator_record (window := window) environment Reference step domain
    outcome finite one index rest History state ready
  fun entry mask =>
    let facts := seen entry mask
    (facts.1, PLift.up (congrArg observe (sequence_store_agreement facts.2.down)))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
