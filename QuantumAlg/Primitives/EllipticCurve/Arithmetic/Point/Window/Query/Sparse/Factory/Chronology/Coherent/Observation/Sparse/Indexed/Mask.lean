/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MaskFamily
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative

/-! # The native phase and scheduled kernel use the same chronological mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] bankTerminalColumnData chronologicalIndex positionForWindowIndex

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel)
  (index : WindowIndex (Nat.add scalarWidth 4))

private def SparseNativeArithmeticAt :=
  let total := Nat.add scalarWidth 4
  let position := @positionForWindowIndex total index
  let numerical := @chronologicalIndex (Nat.add scalarWidth 4) position
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial numerical
  AffinePointNativeOutcome bank services

private def sparseNativeReadoutWidthAt :=
  let position := @positionForWindowIndex (Nat.add scalarWidth 4) index
  let numerical := @chronologicalIndex (Nat.add scalarWidth 4) position
  seedActiveWidth (WindowIndex.queryHighRemaining numerical capacity)
    (WindowIndex.queryLowWidth numerical capacity)

private def SparseNativeMeasuredMaskAt :=
  SparseNativeArithmeticAt base capacity scalarWidth empty params within odd nontrivial
    services index × Bits (sparseNativeReadoutWidthAt capacity scalarWidth index)

private lemma paired_arithmetic_mask_is_native :
    PairedArithmeticOutcome base capacity scalarWidth empty params within odd nontrivial
      services index =
    SparseNativeArithmeticAt base capacity scalarWidth empty params within odd nontrivial
      services index := by
  dsimp only [PairedArithmeticOutcome, maskColumnAt, SparseNativeArithmeticAt,
    AffinePointNativeOutcome]

private lemma paired_readout_width_is_native :
    pairedActualReadoutWidth capacity scalarWidth index =
      sparseNativeReadoutWidthAt capacity scalarWidth index :=
  rfl

private lemma paired_measured_mask_is_native :
    PairedMeasuredOutcome base capacity scalarWidth empty params within odd nontrivial
      services index =
    SparseNativeMeasuredMaskAt base capacity scalarWidth empty params within odd nontrivial
      services index :=
  congrArg₂ Prod
    (paired_arithmetic_mask_is_native base capacity scalarWidth empty params within odd
      nontrivial services index)
    (congrArg Bits (paired_readout_width_is_native capacity scalarWidth index))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
