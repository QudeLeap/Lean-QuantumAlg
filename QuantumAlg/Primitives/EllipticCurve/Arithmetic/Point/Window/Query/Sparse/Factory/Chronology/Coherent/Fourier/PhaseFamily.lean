/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.PairedPhase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Cursor

/-! # One paired phase uses the common retained result cells at each real partial cut -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

private def commonRetainedPhase {ctx : RuntimeCtx .quantum} {total : Nat}
    (results : BitPosition total → CWriteRef ctx (.finite 2))
    (count : Fin 2 → Nat) (within : ∀ stream, count stream ≤ total)
    (store : Store ctx) (original : Branch total) : ℂ :=
  let atStream (stream : Fin 2) :=
    Partner.fourierRows true (count stream)
      (Feedback.retainedPrefix results stream (count stream) (within stream) store)
      (Partner.prefixBits (count stream) (within stream) (pairedSourceWord total original stream))
  atStream 0 * atStream 1

private lemma retained_phase_matches_actual_ports {ctx : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports ctx total active)
    (count : Fin 2 → Nat) (within : ∀ stream, count stream ≤ total)
    (store : Store ctx) (original : Branch total) :
    commonRetainedPhase ports.results count within store original =
      pairedRetainedPhase ports count within store original := rfl

private def commonPhaseAtOffset {ctx : RuntimeCtx .quantum} {total : Nat}
    (results : BitPosition total → CWriteRef ctx (.finite 2))
    (offset : Nat) (within : offset ≤ total + total)
    (store : Store ctx) (original : Branch total) : ℂ :=
  commonRetainedPhase results (writtenStreamPrefix total offset)
    (fun stream => written_stream_le_width total offset stream within) store original

private lemma common_retained_phase_same_counts {ctx : RuntimeCtx .quantum} {total : Nat}
    (results : BitPosition total → CWriteRef ctx (.finite 2))
    {left right : Fin 2 → Nat} (same : left = right)
    (before : ∀ stream, left stream ≤ total) (next : ∀ stream, right stream ≤ total)
    (store : Store ctx) (original : Branch total) :
    commonRetainedPhase results left before store original =
      commonRetainedPhase results right next store original := by
  subst right
  rfl

private lemma initial_common_phase_at_offset {ctx : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports ctx total active) (store : Store ctx)
    (original : Branch total) :
    commonPhaseAtOffset ports.results 0 (Nat.zero_le _) store original = 1 := by
  have empty : writtenStreamPrefix total 0 = fun _ => 0 := by
    funext stream
    unfold writtenStreamPrefix
    split <;> omega
  exact (common_retained_phase_same_counts ports.results empty
    (fun stream => written_stream_le_width total 0 stream (Nat.zero_le _))
    (fun _ => Nat.zero_le total) store original).trans
    ((retained_phase_matches_actual_ports ports _ _ store original).trans
      (paired_retained_phase_empty ports store original))

private lemma complete_common_phase_at_offset {ctx : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports ctx total active) (store : Store ctx)
    (original : Branch total) :
    commonPhaseAtOffset ports.results (total + total) (Nat.le_refl _) store original =
      readoutCoefficient total
        (Decode.storedFrequency ports.results 0 store, Decode.storedFrequency ports.results 1 store)
        original := by
  have allWritten : writtenStreamPrefix total (total + total) = fun _ => total := by
    funext stream
    unfold writtenStreamPrefix
    split <;> omega
  exact (common_retained_phase_same_counts ports.results allWritten
    (fun stream => written_stream_le_width total _ stream (Nat.le_refl _))
    (fun _ => Nat.le_refl total) store original).trans
    ((retained_phase_matches_actual_ports ports _ _ store original).trans
      (paired_retained_phase_complete ports store original))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
