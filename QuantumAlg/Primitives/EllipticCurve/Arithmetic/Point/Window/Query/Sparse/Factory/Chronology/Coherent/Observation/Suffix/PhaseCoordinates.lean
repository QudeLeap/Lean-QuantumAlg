/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Cursor.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Run
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.PhaseFold

/-! # The actual window phase uses the current and next cuts of the original schedule -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

private lemma chronological_phase_moves_with_suffixes
    {ctx : RuntimeCtx .quantum} {width : Nat}
    (references : BitPosition width → CWriteRef ctx (.finite 2))
    (source : Branch width) (entry returned : Store ctx)
    (index : WindowIndex width) (rest : List (WindowIndex width))
    (scheduled : ScheduledSuffix (index :: rest)) :
    let position := positionForWindowIndex index
    chronologicalPhaseAtCut references position.val entry source =
      chronologicalPhaseAtCut references (consumedWindows (index :: rest)) entry source ∧
    chronologicalPhaseAtCut references (position.val + 1) returned source =
      chronologicalPhaseAtCut references (consumedWindows rest) returned source :=
  let matched := prepared_schedule_cut_positions index rest scheduled
  ⟨congrArg (fun processed => chronologicalPhaseAtCut references processed entry source)
      matched.1,
    congrArg (fun processed => chronologicalPhaseAtCut references processed returned source)
      matched.2⟩

private lemma initial_suffix_consumed (width : Nat) :
    consumedWindows (schedule width) = 0 := by
  simp only [consumedWindows, schedule_length, completedWindowCount, Nat.sub_self]

private lemma terminal_suffix_consumed (width : Nat) :
    consumedWindows ([] : List (WindowIndex width)) = completedWindowCount width := by
  simp only [consumedWindows, List.length_nil, Nat.sub_zero]

private def scheduled_initial_phase
    {ctx : RuntimeCtx .quantum} {width active : Nat}
    (ports : Ports ctx width active) (entry : Store ctx) (branch : Branch width) :=
  let initial := initial_chronological_phase ports entry branch
  let transport := congrArg
    (fun steps => chronologicalPhaseAtCut ports.results steps entry branch)
    (initial_suffix_consumed width)
  PLift.up (transport.trans initial)

private def scheduled_terminal_phase
    {ctx : RuntimeCtx .quantum} {width active : Nat}
    (ports : Ports ctx width active) (returned : Store ctx) (branch : Branch width) :=
  let terminal := terminal_chronological_phase ports returned branch
  let transport := congrArg
    (fun steps => chronologicalPhaseAtCut ports.results steps returned branch)
    (terminal_suffix_consumed width)
  PLift.up (transport.trans terminal)

private def chronological_point_column_at_suffix
    {ctx : RuntimeCtx .quantum} {width : Nat} {R : Register}
    (references : BitPosition width → CWriteRef ctx (.finite 2))
    (source : Branch width) (entry returned : Store ctx)
    (index : WindowIndex width) (rest : List (WindowIndex width))
    (scheduled : ScheduledSuffix (index :: rest))
    (basis : Nat → R.Index) (operator : HilbertOperator R) (arithmetic : ℂ) :=
  let position := positionForWindowIndex index
  let cuts := prepared_schedule_cut_positions index rest scheduled
  let rowLaw first last := ColumnPhaseLaw operator (basis first) (basis last) arithmetic
    (chronologicalPhaseAtCut references first entry source)
    (chronologicalPhaseAtCut references last returned source)
  let moved := congrArg₂ rowLaw cuts.1 cuts.2
  fun (actual : rowLaw position.val (position.val + 1)) => PLift.up (moved.mp actual)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
