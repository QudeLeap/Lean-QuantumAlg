/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.CertProjections
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paired.Certified

/-! # The scheduled kernel exposes the exact raw native operator and retained Store -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_measured_window_blocks retype_raw_fed_aligned_kernel

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register)
  {History : Type} [historyFinite : Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)

private def paired_kernel_raw_projections
    (index : WindowIndex (scalarWidth + 4))
    (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
      services Reference state (positionForWindowIndex index)) :=
  let total := Nat.add scalarWidth 4
  let position := positionForWindowIndex index
  let arithmeticIndex := chronologicalIndex total position
  let high := arithmeticIndex.queryHighRemaining capacity
  let low := arithmeticIndex.queryLowWidth capacity
  let outer := chronologicalRetainedContext base capacity scalarWidth empty
  let columns := @raw_fed_aligned_projections params capacity _ high low total
    (windowSourceStart position) (windowSourceLater position) outer
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial arithmeticIndex
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial
    arithmeticIndex
  let scratch := chronologicalScratch base capacity scalarWidth empty
  let coordinates := chronologicalCutCoordinates capacity position
  let last := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services index
  let same := paired_window_code_at base capacity scalarWidth empty params within odd
    nontrivial services index
  @columns bank ports scratch (PairedWindowSource total) coordinates services environment spec
    Reference History historyFinite state clear last same

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
