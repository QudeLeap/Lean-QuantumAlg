/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.ScheduledChoice

/-! # Both physical contexts select the same digit from the original paid source position -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

private lemma scheduled_feed_same_digit {width : Nat} {first last : RuntimeCtx .quantum}
    (capacity : Nat) (position : Fin (completedWindowCount width))
    (outer : Ports first width (windowSourceWidth capacity position))
    (inner : Ports last width (windowSourceWidth capacity position))
    (Reference : Register) (prepared : first.register.Index) (seeded : last.register.Index)
    (source : Branch width) (external : Reference.Index) :
    chosenScheduledDigit capacity position inner Reference seeded source external =
      chosenScheduledDigit capacity position outer Reference prepared source external := by
  let innerDigit := scheduled_feed_selected_digit capacity position inner Reference seeded
    source external
  let outerDigit := scheduled_feed_selected_digit capacity position outer Reference prepared
    source external
  exact (binaryEquiv (windowSourceWidth capacity position)).injective
    (innerDigit.trans outerDigit.symm)

private lemma scheduled_feed_scope_phase {width : Nat} {first last : RuntimeCtx .quantum}
    (capacity : Nat) (position : Fin (completedWindowCount width))
    (outer : Ports first width (windowSourceWidth capacity position))
    (inner : Ports last width (windowSourceWidth capacity position))
    (Reference : Register) (prepared : first.register.Index) (seeded : last.register.Index)
    (source : Branch width) (external : Reference.Index)
    (aligned : ScheduledPhasePorts capacity position outer) :
    FourierPrefixExtension outer (pairedSourceWord width source outer.stream)
      (chosenScheduledDigit capacity position inner Reference seeded source external) := by
  rw [scheduled_feed_same_digit capacity position outer inner Reference prepared seeded
    source external]
  exact scheduled_feed_phase_prefix capacity position outer Reference prepared source external
    aligned

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
