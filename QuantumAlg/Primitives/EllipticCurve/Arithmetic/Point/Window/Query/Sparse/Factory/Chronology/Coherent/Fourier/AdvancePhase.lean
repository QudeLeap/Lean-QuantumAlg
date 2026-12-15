/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.PhaseFamily
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.RecordPhase

/-! # The native measured scalar advances the phase read from the common result cells -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

private lemma retained_same_length {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (stream : Fin 2) {left right : Nat}
    (leftBound : left ≤ total) (rightBound : right ≤ total) (same : left = right)
    (store : Store ctx) (source : Bits total) :
    retainedStreamRow ports stream left leftBound store source =
      retainedStreamRow ports stream right rightBound store source := by
  subst right
  rfl

private def FourierPrefixExtension {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (input : Bits total) (digit : Bits active) : Prop :=
  Partner.prefixBits (active + ports.start)
    ((Nat.add_comm active ports.start).le.trans ports.within) input =
  Partner.blockBits ports.start active
    (Partner.prefixBits ports.start (Feedback.start_bound ports) input) digit

private def RetainedPhaseAdvance {ctx : RuntimeCtx .quantum} {total : Nat}
    (results : BitPosition total → CWriteRef ctx (.finite 2))
    (original returned : Store ctx) (source : Branch total) (readout : ℂ)
    (before after : Fin 2 → Nat)
    (beforeBound : ∀ stream, before stream ≤ total) (afterBound : ∀ stream, after stream ≤ total) :
    Prop :=
  commonRetainedPhase results before beforeBound original source * readout =
    commonRetainedPhase results after afterBound returned source

private lemma two_stream_reverse_distinct (stream : Fin 2) : stream.rev ≠ stream := by
  fin_cases stream <;> decide

private structure RetainedWindowLengths {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) where
  before : Fin 2 → Nat
  after : Fin 2 → Nat
  beforeBound : ∀ stream, before stream ≤ total
  afterBound : ∀ stream, after stream ≤ total
  initial : before ports.stream = ports.start
  advanced : after ports.stream = ports.start + active
  passive : after ports.stream.rev = before ports.stream.rev

private structure RetainedPhaseRecord {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (original paid returned : Store ctx)
    (outcome digit : Bits active) (source : Branch total) : Prop where
  returnedStore : returned = outcomeStore active ports paid outcome
  sameReads : ∀ coordinate : BitPosition total,
    coordinate.1 ≠ ports.stream ∨ coordinate.2.val < ports.start →
    paid.read (.storage (ports.results coordinate).toCStorageRef) =
      original.read (.storage (ports.results coordinate).toCStorageRef)
  selected : FourierPrefixExtension ports (pairedSourceWord total source ports.stream) digit

private lemma advance_retained_phase {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (original paid returned : Store ctx)
    (outcome digit : Bits active) (source : Branch total)
    (lengths : RetainedWindowLengths ports)
    (record : RetainedPhaseRecord ports original paid returned outcome digit source) :
    RetainedPhaseAdvance ports.results original returned source
      (measuredWindowScalar ports paid outcome digit) lengths.before lengths.after
      lengths.beforeBound lengths.afterBound := by
  rcases lengths with ⟨before, after, beforeBound, afterBound, initial, advanced, passive⟩
  obtain ⟨records, same, selected⟩ := record
  let stream := ports.stream
  let other := stream.rev
  let word := pairedSourceWord total source stream
  let otherWord := pairedSourceWord total source other
  have different : other ≠ stream := two_stream_reverse_distinct stream
  have incoming := retained_same_length ports stream (beforeBound stream) (Feedback.start_bound
    ports) initial original word
  have outgoing := retained_same_length ports stream (afterBound stream)
    ((Nat.add_comm active ports.start).le.trans ports.within)
    (advanced.trans (Nat.add_comm _ _)) returned word
  have preserved := retained_same_length ports other (afterBound other) (beforeBound other)
    passive returned otherWord
  have useBefore := paired_retained_phase_active_first ports before beforeBound original source
    stream
  have useAfter := paired_retained_phase_active_first ports after afterBound returned source stream
  have readPhase := actual_window_phase_at_returned_store ports original paid returned outcome
    digit word otherWord other different (before other) (beforeBound other) records same selected
  unfold RetainedPhaseAdvance
  rw [retained_phase_matches_actual_ports, retained_phase_matches_actual_ports,
    ← useBefore, ← useAfter]
  change
    (retainedStreamRow ports stream (before stream) (beforeBound stream) original word *
      retainedStreamRow ports other (before other) (beforeBound other) original otherWord) *
      measuredWindowScalar ports paid outcome digit =
    retainedStreamRow ports stream (after stream) (afterBound stream) returned word *
      retainedStreamRow ports other (after other) (afterBound other) returned otherWord
  rw [incoming, outgoing, preserved]
  exact readPhase

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
