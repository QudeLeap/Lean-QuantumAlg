/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Mask
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Phase.Stores

/-! # The scheduled phase uses the recorded raw measured-mask carrier -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] chronologicalIndex positionForWindowIndex bankTerminalColumnData

private def transport_recorded_phase_mask {A B C : Type} (paired : A = B) (native : B = C) :
    A → C :=
  cast (paired.trans native)

private abbrev scheduled_result_on_measured_mask {Entry Mask Measured Result : Type}
    (claim : Entry → Mask → Result) (decode : Measured → Mask) : Entry → Measured → Result :=
  fun entry mask => claim entry (decode mask)

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (index : WindowIndex (Nat.add scalarWidth 4))

private abbrev ScheduledPhaseReadoutMask :=
  let total := Nat.add scalarWidth 4
  let position := @positionForWindowIndex total index
  let numerical := chronologicalIndex total position
  let bank := chronologicalBankProgramData base capacity scalarWidth empty params
    within odd nontrivial numerical
  SparsePhaseOutcome bank total services

private lemma native_mask_eq_scheduled_readout :
    SparseNativeMeasuredMaskAt base capacity scalarWidth empty params within odd nontrivial
      services index =
    ScheduledPhaseReadoutMask base capacity scalarWidth empty params within odd nontrivial
      services index := by
  dsimp only [ScheduledPhaseReadoutMask, SparsePhaseOutcome, SparseNativeMeasuredMaskAt,
    SparseNativeArithmeticAt, sparseNativeReadoutWidthAt, AffinePointNativeOutcome,
    chronologicalRetainedBank]

private def sparse_mask_for_scheduled_claim :=
  let same := @paired_measured_mask_is_native base capacity scalarWidth empty params within
    odd nontrivial services index
  let recorded := @native_mask_eq_scheduled_readout base capacity scalarWidth empty params within
    odd nontrivial services index
  transport_recorded_phase_mask same recorded

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
