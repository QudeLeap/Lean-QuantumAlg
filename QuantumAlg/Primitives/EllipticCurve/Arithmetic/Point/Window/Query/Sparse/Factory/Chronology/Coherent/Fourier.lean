/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.QFT.Semiclassical.Partner.Phases
import all QuantumAlg.Primitives.QFT.Semiclassical.Partner.Scalars
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Feedback.Append
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Feedback.Prefix

/-! # Appending the exact negative Fourier row at each real measured suffix -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
  (ports : Ports ctx totalBits active)

private def retainedStreamRow (stream : Fin 2) (count : Nat) (within : count ≤ totalBits)
    (stored : Store ctx) (label : Bits totalBits) : ℂ :=
  Partner.fourierRows true count
    (Feedback.retainedPrefix ports.results stream count within stored)
    (Partner.prefixBits count within label)

private def measuredWindowScalar (stored : Store ctx) (outcome digit : Bits active) : ℂ :=
  Partner.fourierRows true active outcome digit *
    Partner.phaseBasis active
      (Partner.suffixPhases true ports.start active (fun _ => 1)
        (Feedback.storedPrefix ports stored)) digit

private lemma measured_row_appends (stored : Store ctx) (outcome digit : Bits active)
    (label : Bits totalBits)
    (input : Partner.prefixBits (active + ports.start) (by have := ports.within; omega) label =
      Partner.blockBits ports.start active
        (Partner.prefixBits ports.start (Feedback.start_bound ports) label) digit) :
    retainedStreamRow ports ports.stream ports.start (Feedback.start_bound ports) stored label *
        measuredWindowScalar ports stored outcome digit =
      retainedStreamRow ports ports.stream (active + ports.start)
        (by have := ports.within; omega) (outcomeStore active ports stored outcome) label := by
  have output := Feedback.retainedPrefix_append ports stored
    (outcomeStore active ports stored outcome) outcome
    (window_outcomeStore_past_read ports stored outcome)
    (fun bit => Fin.ext (window_outcomeStore_binary_read ports stored outcome bit))
  unfold retainedStreamRow measuredWindowScalar
  rw [output, input, Feedback.retainedPrefix_before]
  have split := Partner.qftPartner_fourierRows_phaseBasis_blocks true ports.start active
    (fun _ => 1) (Feedback.storedPrefix ports stored)
    (Partner.prefixBits ports.start (Feedback.start_bound ports) label) outcome digit
  have prefixUnit : Partner.phaseBasis ports.start
      (Partner.prefixFamily active ports.start (fun _ => 1))
      (Partner.prefixBits ports.start (Feedback.start_bound ports) label) = 1 :=
    Partner.phaseBasis_one ports.start _
  rw [Partner.phaseBasis_one, mul_one, prefixUnit, mul_one] at split
  exact (split.trans (mul_comm _ _)).symm

private lemma measured_other_stream_row (stream : Fin 2) (different : stream ≠ ports.stream)
    (count : Nat) (within : count ≤ totalBits) (stored : Store ctx)
    (outcome : Bits active) (label : Bits totalBits) :
    retainedStreamRow ports stream count within (outcomeStore active ports stored outcome) label =
      retainedStreamRow ports stream count within stored label := by
  unfold retainedStreamRow
  rw [Feedback.retainedPrefix_congr ports.results stream count within]
  intro previous
  apply window_outcomeStore_read_untouched
  intro current same
  have equal := ports.results_injective same
  exact different (congrArg Prod.fst equal).symm

private lemma complete_retained_stream_row (stream : Fin 2) (stored : Store ctx)
    (label : Bits totalBits) :
    retainedStreamRow ports stream totalBits (Nat.le_refl totalBits) stored label =
      Partner.fullRows true totalBits (Decode.storedFrequency ports.results stream stored) label :=
  Feedback.retainedPrefix_fullRows true ports.results stream stored label

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
