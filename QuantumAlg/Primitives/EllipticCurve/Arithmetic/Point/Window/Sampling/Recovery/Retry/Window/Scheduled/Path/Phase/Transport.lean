/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Raw.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Phase.Cuts

/-! # Transport an admitted raw phase to the scheduled operator and cut coordinates. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

private def ScheduledPathCutPhase {ctx : RuntimeCtx .quantum} {width : Nat} {R : Register}
    (results : BitPosition width → CWriteRef ctx (.finite 2)) (position : Nat)
    (original returned : Store ctx) (source : Branch width)
    (operator : HilbertOperator R) (ahead after : R.Index) (arithmetic : ℂ) : Prop :=
  let first : ℂ := @chronologicalPhaseAtCut ctx width results position original source
  let last : ℂ := @chronologicalPhaseAtCut ctx width results (Nat.succ position) returned source
  @ColumnPhaseLaw R operator ahead after arithmetic first last

private lemma scheduled_path_column_phase_transport {R : Register}
    {raw scheduled : HilbertOperator R} (sameOperator : scheduled = raw)
    {ahead after : R.Index} {arithmetic rawBefore rawAfter first last : ℂ}
    (sameBefore : rawBefore = first) (sameAfter : rawAfter = last)
    (proved : ColumnPhaseLaw raw ahead after arithmetic rawBefore rawAfter) :
    ColumnPhaseLaw scheduled ahead after arithmetic first last := by
  subst scheduled
  subst first
  subst last
  exact proved

private lemma scheduled_path_phase_at_cut_of_raw
    {ctx : RuntimeCtx .quantum} {width active : Nat} {R : Register}
    (ports : Ports ctx width active) (capacity : Nat) (position : Fin (completedWindowCount width))
    (cuts : ScheduledPhasePorts capacity position ports)
    (original returned : Store ctx) (source : Branch width)
    (raw scheduled : HilbertOperator R) (sameOperator : scheduled = raw)
    (ahead after : R.Index) (arithmetic : ℂ)
    (proved : let lengths := window_phase_lengths_at_cut capacity position ports cuts
      ScheduledPathRawColumnPhase ports lengths original returned source raw ahead after
        arithmetic) :
    ScheduledPathCutPhase ports.results position.val original returned source scheduled ahead after
      arithmetic := by
  let lengths := window_phase_lengths_at_cut capacity position ports cuts
  let retained := @commonRetainedPhase ctx width ports.results
  let chronological := @chronologicalPhaseAtCut ctx width ports.results
  let rawBefore := retained lengths.before lengths.beforeBound original source
  let rawAfter := retained lengths.after lengths.afterBound returned source
  let first := chronological position.val original source
  let last := chronological (Nat.succ position.val) returned source
  let equality := scheduled_path_phase_cut_values ports capacity position cuts original returned
    source
  exact @scheduled_path_column_phase_transport R raw scheduled sameOperator ahead after arithmetic
    rawBefore rawAfter first last equality.1 equality.2 proved

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
