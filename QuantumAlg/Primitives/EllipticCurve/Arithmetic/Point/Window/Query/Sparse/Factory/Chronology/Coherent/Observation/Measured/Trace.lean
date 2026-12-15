/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ResultTrace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.PhaseFold

/-! # The actual scheduled measured kernel carries every retained write to its own exit -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable {total : Nat} {ctx : RuntimeCtx .quantum} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}
  {window : WindowIndex total →
    Circuit (.quantum AlgorithmGate.model .empty operations services) ctx ctx true}
  (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
    services).Environment) (Reference : Register)
  (step : WindowStepState window Reference)
  (domain : WindowInputDomain total ctx services Reference)
  (arithmetic : WindowIndex total → Type) (width : WindowIndex total → Nat)
  (finite : ∀ index, Fintype (arithmetic index × Bits (width index)))
  (one : ∀ index (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)),
    domain index History state →
    letI := finite index
    AlignedMeasuredColumn (Outcome := arithmetic index × Bits (width index))
      state (step index History state))
  (position : ∀ index, Fin (width index) → BitPosition total)
  (results : BitPosition total → CWriteRef ctx (.finite 2))

private def OneWindowWriteTrace : Prop :=
  ∀ index (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (ready : domain index History state)
    (entry : Store ctx × (services.HiddenState × History))
    (outcome : arithmetic index × Bits (width index)),
    letI := finite index
    let actual := one index History state ready
    WindowWriteTrace position results entry.1
      (actual.kernel.record entry outcome).1 [index] (outcome.2, ())

private lemma actual_fed_result_trace
    (realWrite : OneWindowWriteTrace Reference step domain arithmetic width finite one
      position results)
    (indices : List (WindowIndex total))
    (noOverwrite : indices.Pairwise (fun current later => ∀ bit next,
      position current bit ≠ position later next)) :
    ∀ (History : Type) [Fintype History]
      (state : State ctx Reference (services.HiddenState × History))
      (ready : windowSequenceDomain window Reference step domain indices History state)
      (entry : Store ctx × (services.HiddenState × History))
      (mask : ChronologicalMasks (fun index => arithmetic index × Bits (width index)) indices),
      letI := chronologicalMaskFintype finite indices
      let actual := certified_fed_outcome_product (window := window) environment Reference step
        domain _ finite one indices History state ready
      WindowWriteTrace position results entry.1 (actual.kernel.record entry mask).1 indices
        (chronologicalMaskTags arithmetic width indices mask).1 := by
  induction indices with
  | nil =>
      intro History _ state ready entry mask
      exact write_trace_id position results entry.1
  | cons index rest inductionHypothesis =>
      intro History _ state ready entry mask
      let first := one index History state ready.1
      let next := first.kernel.record entry mask.1
      let remainder := step index History state
      have firstWrite := realWrite index History state ready.1 entry mask.1
      have others := (List.pairwise_cons.mp noOverwrite)
      have lastWrite := inductionHypothesis others.2 _ remainder ready.2 next mask.2
      let measured := actual_fed_cons_store_law (window := window) environment
        Reference step domain _ finite one (fun store : Store ctx => store) index rest History state
        ready entry mask
      exact write_traces_compose position results entry.1 next.1 _ _ index rest mask.1.2 _
        firstWrite lastWrite others.1 measured.2.down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
