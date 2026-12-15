/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Suffix.PhaseCoordinates
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.GoodFiber
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.StoredFrequency

/-! # The initial phase and the terminal paired Fourier coefficient use the retained array -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma sparse_chronological_position_zero (width : Nat) :
    0 < completedWindowCount (width + 4) := by
  change 0 < windowCount (width + 4) + windowCount (width + 4)
  unfold windowCount QuantumAlg.Nat.FixedWidth.Window.Chronology.windowCount
  split <;> omega

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private def sparse_observation_ports :=
  let width := scalarWidth + 4
  let current := chronologicalIndex width ⟨0, sparse_chronological_position_zero scalarWidth⟩
  chronologicalPorts base capacity scalarWidth empty params within odd nontrivial current

private def actual_sparse_initial_phase (branch : originalCompleteBranch scalarWidth)
    (store : Store (chronologicalRetainedContext base capacity scalarWidth empty)) :=
  let ports := sparse_observation_ports base capacity scalarWidth empty params within odd
    nontrivial
  scheduled_initial_phase ports store branch

private def actual_sparse_terminal_phase (branch : originalCompleteBranch scalarWidth)
    (store : Store (chronologicalRetainedContext base capacity scalarWidth empty)) :=
  let ports := sparse_observation_ports base capacity scalarWidth empty params within odd
    nontrivial
  scheduled_terminal_phase ports store branch


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
