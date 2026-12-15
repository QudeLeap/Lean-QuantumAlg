/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Terminal

/-! # The paired retained phase has the original empty and complete Fourier endpoints -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

private def pairedRetainedPhase {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (count : Fin 2 → Nat) (within : ∀ stream, count stream ≤ total)
    (store : Store ctx) (original : Branch total) : ℂ :=
  retainedStreamRow ports 0 (count 0) (within 0) store
    ((binaryEquiv total).symm original.1) *
  retainedStreamRow ports 1 (count 1) (within 1) store
    ((binaryEquiv total).symm original.2)

private def pairedSourceWord (total : Nat) (original : Branch total) (stream : Fin 2) :
    Bits total :=
  (binaryEquiv total).symm (if stream.val = 0 then original.1 else original.2)

private lemma paired_retained_phase_active_first {ctx : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports ctx total active)
    (count : Fin 2 → Nat) (within : ∀ stream, count stream ≤ total)
    (store : Store ctx) (original : Branch total) (selected : Fin 2) :
    let other := selected.rev
    retainedStreamRow ports selected (count selected) (within selected) store
      (pairedSourceWord total original selected) *
    retainedStreamRow ports other (count other) (within other) store
      (pairedSourceWord total original other) =
      pairedRetainedPhase ports count within store original := by
  intro other
  fin_cases selected
  · rfl
  · exact mul_comm _ _

private lemma retained_row_empty {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (stream : Fin 2) (store : Store ctx) (input : Bits total) :
    retainedStreamRow ports stream 0 (Nat.zero_le total) store input = 1 := rfl

private lemma paired_retained_phase_empty {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (store : Store ctx) (original : Branch total) :
    pairedRetainedPhase ports (fun _ => 0) (fun _ => Nat.zero_le total) store original = 1 := by
  unfold pairedRetainedPhase
  rw [retained_row_empty, retained_row_empty, one_mul]

private lemma paired_retained_phase_complete {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (store : Store ctx) (original : Branch total) :
    pairedRetainedPhase ports (fun _ => total) (fun _ => Nat.le_refl total) store original =
      readoutCoefficient total
        (Decode.storedFrequency ports.results 0 store, Decode.storedFrequency ports.results 1 store)
        original :=
  paired_retained_rows_complete ports store original

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
