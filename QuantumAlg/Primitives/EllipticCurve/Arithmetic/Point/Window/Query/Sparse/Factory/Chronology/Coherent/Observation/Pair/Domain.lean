/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ReachablePair

/-! # The same actual per-window columns keep the entire original paired schedule admissible -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling

noncomputable section

variable {totalBits : Nat} {ctx : RuntimeCtx .quantum} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}
  {window : WindowIndex totalBits →
    Circuit (.quantum AlgorithmGate.model .empty operations services) ctx ctx true}
  (Reference : Register)
  (step : WindowStepState window Reference)
  (domain : WindowInputDomain totalBits ctx services Reference)
  (outcome : WindowIndex totalBits → Type) (finite : ∀ index, Fintype (outcome index))
  (one : ∀ index (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)),
    domain index History state →
    letI := finite index
    AlignedMeasuredColumn (Outcome := outcome index) state (step index History state))
  (first last : List (WindowIndex totalBits) → (ctx.register.prod Reference).Index)
  (phaseFirst phaseLast : List (WindowIndex totalBits) → Store ctx → ℂ)
  (legal : List (WindowIndex totalBits) → Store ctx → Prop)
  (arithmetic : ∀ index, outcome index → ℂ)

private def pairedSuffixInvariant (indices : List (WindowIndex totalBits)) (History : Type)
    [Fintype History] (state : State ctx Reference (services.HiddenState × History)) : Prop :=
  SupportedPairRecords state (first indices) (last indices) (fun entry => legal indices entry.1)

private lemma advance_paired_phase_columns
    (left : OneWindowPhase Reference step domain outcome finite one first phaseFirst legal
      arithmetic)
    (right : OneWindowPhase Reference step domain outcome finite one last phaseLast legal
      arithmetic)
    (index : WindowIndex totalBits) (rest : List (WindowIndex totalBits))
    (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (ready : domain index History state)
    (supported : pairedSuffixInvariant Reference first last legal (index :: rest) History state) :
    pairedSuffixInvariant Reference first last legal rest (History × (window index).Path)
      (step index History state) := by
  let chosen := one index History state ready
  let readyFirst := left index rest History state ready
  let readyLast := right index rest History state ready
  apply supported_pair_records_advance chosen (first (index :: rest)) (last (index :: rest))
    (first rest) (last rest) (fun entry => legal (index :: rest) entry.1)
    (fun entry => legal rest entry.1) supported
  constructor
  · intro entry observed allowed
    exact column_phase_has_action _ _ _ _ _ _ (readyFirst entry observed allowed).2
  · intro entry observed allowed
    exact column_phase_has_action _ _ _ _ _ _ (readyLast entry observed allowed).2
  · intro entry observed allowed
    exact (readyFirst entry observed allowed).1

private lemma paired_measured_schedule_domain
    (left : OneWindowPhase Reference step domain outcome finite one first phaseFirst legal
      arithmetic)
    (right : OneWindowPhase Reference step domain outcome finite one last phaseLast legal
      arithmetic)
    (safe : ∀ index rest (History : Type) [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      pairedSuffixInvariant Reference first last legal (index :: rest) History state →
        domain index History state)
    (indices : List (WindowIndex totalBits)) (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (supported : pairedSuffixInvariant Reference first last legal indices History state) :
    windowSequenceDomain window Reference step domain indices History state :=
  window_sequence_domain_of_invariant window Reference step domain
    (pairedSuffixInvariant Reference first last legal) safe
    (fun index rest history _ current valid =>
      advance_paired_phase_columns Reference step domain outcome finite one first last phaseFirst
        phaseLast legal arithmetic left right index rest history current
        (safe index rest history current valid) valid) indices History state supported

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
