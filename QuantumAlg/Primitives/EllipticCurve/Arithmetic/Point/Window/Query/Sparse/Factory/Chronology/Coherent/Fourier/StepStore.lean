/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Pair

/-! # Fourier rows use the complete paid return and the same previously written cells -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma retained_row_of_same_reads {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (stream : Fin 2) (length : Nat) (within : length ≤ total)
    (original paid : Store ctx) (source : Bits total)
    (kept : ∀ bit : Fin length, paid.read (.storage
        (ports.results (stream, Fin.castLE within bit)).toCStorageRef) =
      original.read (.storage (ports.results (stream, Fin.castLE within bit)).toCStorageRef)) :
    retainedStreamRow ports stream length within paid source =
      retainedStreamRow ports stream length within original source := by
  unfold retainedStreamRow
  rw [Feedback.retainedPrefix_congr ports.results stream length within original paid kept]

private lemma actual_point_appends_paired_rows {ctx : RuntimeCtx .quantum}
    {totalBits active : Nat} (ports : Ports ctx totalBits active) (original paid : Store ctx)
    (outcome digit : Bits active) (source otherSource : Bits totalBits)
    (other : Fin 2) (different : other ≠ ports.stream) (otherRead : Nat)
    (otherWithin : otherRead ≤ totalBits)
    (activeKept : retainedStreamRow ports ports.stream ports.start
      (Feedback.start_bound ports) paid source =
      retainedStreamRow ports ports.stream ports.start
        (Feedback.start_bound ports) original source)
    (passiveKept : retainedStreamRow ports other otherRead otherWithin paid otherSource =
      retainedStreamRow ports other otherRead otherWithin original otherSource)
    (input : Partner.prefixBits (active + ports.start) (by have := ports.within; omega) source =
      Partner.blockBits ports.start active
        (Partner.prefixBits ports.start (Feedback.start_bound ports) source) digit) :
    let incoming := retainedStreamRow ports ports.stream ports.start
      (Feedback.start_bound ports) original source *
      retainedStreamRow ports other otherRead otherWithin original otherSource
    let returned := outcomeStore active ports paid outcome
    incoming * measuredWindowScalar ports paid outcome digit =
      retainedStreamRow ports ports.stream (active + ports.start) (by have := ports.within; omega)
        returned source *
      retainedStreamRow ports other otherRead otherWithin returned otherSource := by
  intro incoming returned
  unfold incoming
  rw [← activeKept, ← passiveKept]
  exact measured_paired_rows_step ports paid outcome digit source otherSource other
    different otherRead otherWithin input

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
