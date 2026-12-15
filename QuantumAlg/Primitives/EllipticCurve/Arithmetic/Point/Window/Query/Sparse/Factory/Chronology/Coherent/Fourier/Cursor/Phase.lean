/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.AdvancePhase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.CoordinateSchedule

/-! # The offset of each original chronological stage selects its actual retained Fourier rows -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumFourierTransform.Semiclassical.Window
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

private def chronologicalPhaseAtCut {ctx : RuntimeCtx .quantum} {width : Nat}
    (results : BitPosition width → CWriteRef ctx (.finite 2)) (processed : Nat)
    (store : Store ctx) (source : Branch width) : ℂ :=
  commonPhaseAtOffset results (chronologicalSourceOffset width processed)
    (chronological_source_offset_le width processed) store source

private structure ScheduledPhasePorts {ctx : RuntimeCtx .quantum} {width active : Nat}
    (capacity : Nat) (position : Fin (completedWindowCount width))
    (ports : Ports ctx width active) : Prop where
  sameStream : ports.stream = (chronologicalIndex width position).stream
  sameStart : ports.start = (chronologicalIndex width position).start
  sameWidth : active = windowSourceWidth capacity position

private def window_phase_lengths_at_cut {ctx : RuntimeCtx .quantum} {width active : Nat}
    (capacity : Nat) (position : Fin (completedWindowCount width))
    (ports : Ports ctx width active)
    (scheduled : ScheduledPhasePorts capacity position ports) :
    @RetainedWindowLengths ctx width active ports :=
  let entered := chronologicalSourceOffset width position.val
  let exited := chronologicalSourceOffset width (position.val + 1)
  let before := writtenStreamPrefix width entered
  let after := writtenStreamPrefix width exited
  let other := ports.stream.rev
  let different : other ≠ (chronologicalIndex width position).stream :=
    fun equal => two_stream_reverse_distinct ports.stream (equal.trans scheduled.sameStream.symm)
  let actual := actual_window_prefix_lengths capacity position other different
  let incoming := (congrArg before scheduled.sameStream).trans
    (actual.1.trans scheduled.sameStart.symm)
  let moved := congrArg₂ Nat.add scheduled.sameStart.symm scheduled.sameWidth.symm
  let outgoing := (congrArg after scheduled.sameStream).trans (actual.2.1.trans moved)
  { before := before
    after := after
    beforeBound := fun stream => written_stream_le_width width entered stream
      (chronological_source_offset_le width position.val)
    afterBound := fun stream => written_stream_le_width width exited stream
      (chronological_source_offset_le width (position.val + 1))
    initial := incoming
    advanced := outgoing
    passive := actual.2.2 }

private lemma phase_offset_agrees {ctx : RuntimeCtx .quantum} {width : Nat}
    (results : BitPosition width → CWriteRef ctx (.finite 2)) {before after : Nat}
    (same : before = after) (first : before ≤ width + width) (last : after ≤ width + width)
    (store : Store ctx) (source : Branch width) :
    commonPhaseAtOffset results before first store source =
      commonPhaseAtOffset results after last store source := by
  subst after
  rfl

private lemma initial_chronological_phase {ctx : RuntimeCtx .quantum} {width active : Nat}
    (ports : Ports ctx width active) (store : Store ctx) (source : Branch width) :
    chronologicalPhaseAtCut ports.results 0 store source = 1 :=
  (phase_offset_agrees ports.results (chronological_source_offset_initial width)
    (chronological_source_offset_le width 0) (Nat.zero_le _) store source).trans
    (initial_common_phase_at_offset ports store source)

private lemma terminal_chronological_phase {ctx : RuntimeCtx .quantum} {width active : Nat}
    (ports : Ports ctx width active) (store : Store ctx) (source : Branch width) :
    chronologicalPhaseAtCut ports.results (completedWindowCount width) store source =
      readoutCoefficient width
        (Decode.storedFrequency ports.results 0 store, Decode.storedFrequency ports.results 1 store)
        source :=
  (phase_offset_agrees ports.results (chronological_source_offset_final width)
    (chronological_source_offset_le width (completedWindowCount width)) (Nat.le_refl _)
    store source).trans (complete_common_phase_at_offset ports store source)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
