/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.AtPosition
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.Address.Selected
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Cursor.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.SelectedDigit

/-! # One physically selected digit drives both the original table row and the retained phase -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

variable {width : Nat} {ctx : RuntimeCtx .quantum} (capacity : Nat)
  (position : Fin (completedWindowCount width))
  (ports : Ports ctx width (windowSourceWidth capacity position))
  (Reference : Register) (prepared : ctx.register.Index)
  (source : Branch width) (external : Reference.Index)

private lemma scheduled_source_start_of_ports
    (schedule : ScheduledPhasePorts capacity position ports) :
    windowSourceStart position =
      if ports.stream.val = 0 then ports.start else width + ports.start :=
  congrArg₂ (fun (stream : Fin 2) (first : Nat) =>
    if stream.val = 0 then first else width + first)
    schedule.sameStream.symm schedule.sameStart.symm

private abbrev chosenScheduledDigit :=
  let fed := scheduled_fed_basis capacity position ports Reference prepared source external
  (bankCoordinates ports.wires ports.qubits fed.1).1

private lemma scheduled_feed_table_digit
    (schedule : ScheduledPhasePorts capacity position ports) :
    binaryEquiv (windowSourceWidth capacity position)
      (chosenScheduledDigit capacity position ports Reference prepared source external) =
      originalWindowQueryDigit source (chronologicalIndex width position) capacity := by
  let rows := chronologicalIndex width position
  let fits := window_source_widths capacity position
  let start := scheduled_source_start_of_ports capacity position ports schedule
  let head := scheduled_feed_selected_digit capacity position ports Reference prepared
    source external
  let address := (selected_segment_original_table_digit rows ports fits start
    schedule.sameStream schedule.sameStart source).down
  exact head.trans address

private lemma scheduled_feed_phase_prefix
    (schedule : ScheduledPhasePorts capacity position ports) :
    FourierPrefixExtension ports (pairedSourceWord width source ports.stream)
      (chosenScheduledDigit capacity position ports Reference prepared source external) := by
  let fits := window_source_widths capacity position
  let start := scheduled_source_start_of_ports capacity position ports schedule
  let chosen := scheduled_feed_selected_digit capacity position ports Reference prepared
    source external
  let digit := chosenScheduledDigit capacity position ports Reference prepared source external
  exact (actual_selected_digit_extends_input ports fits start source digit chosen).down

private lemma scheduled_feed_reference
    (blank : (bankCoordinates ports.wires ports.qubits prepared).1 =
      Partner.zeroBits (windowSourceWidth capacity position)) :
    (scheduled_fed_basis capacity position ports Reference prepared source external).2 =
      (sourceCutAt width (position.val + 1) source, external) :=
  Prod.ext (scheduled_feed_consumes_source capacity position ports Reference prepared
    source external blank) rfl

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
