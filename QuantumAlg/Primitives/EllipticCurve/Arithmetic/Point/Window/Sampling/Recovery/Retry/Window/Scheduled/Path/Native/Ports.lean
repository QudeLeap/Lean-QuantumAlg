/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Prefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Actual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Source.Advance
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Ports

/-! # The actual retry-window ports at the active chronological width -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling QuantumFourierTransform.Semiclassical.Window

private noncomputable def retry_native_cut_ports (base : RuntimeCtx .quantum)
    (capacity scalarWidth : Nat) (empty : base.quantumWires = [])
    (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (position : ChronologicalPosition scalarWidth) :
    let total := Nat.add scalarWidth 4
    Ports (RetryContext base capacity scalarWidth empty) total
      (@windowSourceWidth total capacity position) :=
  retry_affine_ports base capacity scalarWidth empty params within odd nontrivial position

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
