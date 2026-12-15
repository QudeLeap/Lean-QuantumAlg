/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Cursor.Phase

/-! # Identify the retained phase scalars at the two chronological cuts. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

private lemma scheduled_path_phase_cut_values
    {ctx : RuntimeCtx .quantum} {width active : Nat}
    (ports : Ports ctx width active) (capacity : Nat) (position : Fin (completedWindowCount width))
    (cuts : ScheduledPhasePorts capacity position ports)
    (original returned : Store ctx) (source : Branch width) :
    let lengths := window_phase_lengths_at_cut capacity position ports cuts
    let retained := @commonRetainedPhase ctx width ports.results
    let chronological := @chronologicalPhaseAtCut ctx width ports.results
    let oldPhase := retained lengths.before lengths.beforeBound original source
    let newPhase := retained lengths.after lengths.afterBound returned source
    oldPhase = chronological position.val original source ∧
      newPhase = chronological (Nat.succ position.val) returned source := by
  intro lengths retained chronological oldPhase newPhase
  constructor <;> rfl

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
