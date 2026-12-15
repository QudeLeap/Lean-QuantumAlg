/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paired.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Kernel.Cast
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Run

/-! # Align the exact retained outcome kernel with the canonical window path -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register)
  {History : Type} [Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)

private def paired_fed_window_kernel
    (index : WindowIndex (scalarWidth + 4))
    (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
      services Reference state (positionForWindowIndex index)) :=
  let position := positionForWindowIndex index
  let arithmeticIndex := chronologicalIndex (scalarWidth + 4) position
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
  retype_raw_fed_path_kernel bank ports scratch coordinates services environment spec
    Reference state clear (last := last) same

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
