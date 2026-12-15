/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.StepStore

/-! # The physical returned Store supplies the new prefix phase for each recorded window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma prior_stream_retained_row {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (stream : Fin 2) (length : Nat) (within : length ≤ total)
    (original paid : Store ctx) (source : Bits total)
    (safe : ∀ bit : Fin length, stream ≠ ports.stream ∨ bit.val < ports.start)
    (same : ∀ coordinate : BitPosition total,
      coordinate.1 ≠ ports.stream ∨ coordinate.2.val < ports.start →
      paid.read (.storage (ports.results coordinate).toCStorageRef) =
        original.read (.storage (ports.results coordinate).toCStorageRef)) :
    retainedStreamRow ports stream length within paid source =
      retainedStreamRow ports stream length within original source :=
  retained_row_of_same_reads ports stream length within original paid source
    (fun bit => same (stream, Fin.castLE within bit) (safe bit))

private lemma actual_window_phase_at_returned_store {ctx : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports ctx total active)
    (original paid returned : Store ctx) (outcome digit : Bits active)
    (source otherSource : Bits total) (other : Fin 2)
    (different : other ≠ ports.stream) (otherRead : Nat) (otherWithin : otherRead ≤ total)
    (records : returned = outcomeStore active ports paid outcome)
    (same : ∀ coordinate : BitPosition total,
      coordinate.1 ≠ ports.stream ∨ coordinate.2.val < ports.start →
      paid.read (.storage (ports.results coordinate).toCStorageRef) =
        original.read (.storage (ports.results coordinate).toCStorageRef))
    (input : Partner.prefixBits (active + ports.start) (by have := ports.within; omega) source =
      Partner.blockBits ports.start active
        (Partner.prefixBits ports.start (Feedback.start_bound ports) source) digit) :
    let within : active + ports.start ≤ total := by have := ports.within; omega
    (retainedStreamRow ports ports.stream ports.start (Feedback.start_bound ports) original source *
      retainedStreamRow ports other otherRead otherWithin original otherSource) *
      measuredWindowScalar ports paid outcome digit =
    retainedStreamRow ports ports.stream (active + ports.start) within returned source *
      retainedStreamRow ports other otherRead otherWithin returned otherSource := by
  let within : active + ports.start ≤ total := by have := ports.within; omega
  let activeKept := prior_stream_retained_row ports ports.stream ports.start
    (Feedback.start_bound ports) original paid source (fun bit => Or.inr bit.isLt) same
  let passiveKept := prior_stream_retained_row ports other otherRead otherWithin original paid
    otherSource (fun _ => Or.inl different) same
  let readPhases (store : Store ctx) :=
    retainedStreamRow ports ports.stream (active + ports.start) within store source *
      retainedStreamRow ports other otherRead otherWithin store otherSource
  let transport := congrArg readPhases records.symm
  let prior :=
    retainedStreamRow ports ports.stream ports.start (Feedback.start_bound ports) original source *
      retainedStreamRow ports other otherRead otherWithin original otherSource
  let weight := prior * measuredWindowScalar ports paid outcome digit
  let step := actual_point_appends_paired_rows ports original paid outcome digit source
    otherSource other different otherRead otherWithin activeKept passiveKept input
  let spelled : weight = readPhases (outcomeStore active ports paid outcome) := step
  let aligned : weight = readPhases returned := spelled.trans transport
  exact aligned

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
