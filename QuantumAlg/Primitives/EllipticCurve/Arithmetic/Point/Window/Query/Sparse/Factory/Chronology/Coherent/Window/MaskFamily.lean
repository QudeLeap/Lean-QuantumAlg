/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Source.Advance
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Mass
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Mask.Rows

/-! # The finite mask family for the same actual sparse windows has unit arithmetic mass -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open scoped BigOperators

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params) (services : ClassicalOracleModel)

private abbrev maskColumnAt (index : WindowIndex (scalarWidth + 4)) :=
  let cursor := positionForWindowIndex index
  let actual := chronologicalIndex (scalarWidth + 4) cursor
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial actual
  bankTerminalColumnData bank

private abbrev PairedArithmeticOutcome (index : WindowIndex (scalarWidth + 4)) :=
  let column := maskColumnAt base capacity scalarWidth empty params within odd nontrivial index
  CompletePointOutcome column.physical column.source (services := services)

@[instance_reducible] private def pairedArithmeticOutcomeFinite
    (index : WindowIndex (scalarWidth + 4)) :
    Fintype (PairedArithmeticOutcome base capacity scalarWidth empty params within odd
      nontrivial services index) := by
  let column := maskColumnAt base capacity scalarWidth empty params within odd nontrivial index
  exact inferInstanceAs
    (Fintype (CompletePointOutcome column.physical column.source (services := services)))

private abbrev pairedActualReadoutWidth (index : WindowIndex (scalarWidth + 4)) :=
  windowSourceWidth capacity (positionForWindowIndex index)

private abbrev PairedMeasuredOutcome (index : WindowIndex (scalarWidth + 4)) :=
  PairedArithmeticOutcome base capacity scalarWidth empty params within odd nontrivial
    services index × Bits (pairedActualReadoutWidth capacity scalarWidth index)

@[instance_reducible] private def pairedMeasuredOutcomeFinite
    (index : WindowIndex (scalarWidth + 4)) :
    Fintype (PairedMeasuredOutcome base capacity scalarWidth empty params within odd
      nontrivial services index) := by
  letI := pairedArithmeticOutcomeFinite base capacity scalarWidth empty params within odd
    nontrivial services index
  exact inferInstance

private lemma actual_paired_arithmetic_step_mass (index : WindowIndex (scalarWidth + 4)) :
    letI := pairedArithmeticOutcomeFinite base capacity scalarWidth empty params within odd
      nontrivial services index
    ∑ _outcome : PairedArithmeticOutcome base capacity scalarWidth empty params within odd
      nontrivial services index, ‖Inputs.originalPointWordAmplitude capacity‖ ^ 2 = 1 := by
  let column := maskColumnAt base capacity scalarWidth empty params within odd nontrivial index
  exact chronological_point_recorded_mass column.physical column.source (services := services)

private lemma actual_paired_arithmetic_mask_mass (indices : List (WindowIndex (scalarWidth + 4))) :
    let mask := PairedArithmeticOutcome base capacity scalarWidth empty params within odd
      nontrivial services
    let finite := pairedArithmeticOutcomeFinite base capacity scalarWidth empty params within odd
      nontrivial services
    letI := chronologicalMaskFintype finite indices
    ∑ outcome : ChronologicalMasks mask indices,
      ‖arithmeticMaskAmplitude (fun _ _ => Inputs.originalPointWordAmplitude capacity)
        indices outcome‖ ^ 2 = 1 :=
  arithmetic_mask_mass
    (pairedArithmeticOutcomeFinite base capacity scalarWidth empty params within odd
      nontrivial services) (fun _ _ => Inputs.originalPointWordAmplitude capacity)
    (actual_paired_arithmetic_step_mass base capacity scalarWidth empty params within odd
      nontrivial services) indices

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
