/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Register
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Cut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Prefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Source.Advance

/-! # The exact paired-source equivalence at the original retry cut -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Sampling

private noncomputable def retry_native_cut_coordinates (capacity scalarWidth : Nat)
    (position : ChronologicalPosition scalarWidth) :
    let total := Nat.add scalarWidth 4
    let before := @windowSourceStart total position
    let active := @windowSourceWidth total capacity position
    let later := @windowSourceLater total position
    (PairedWindowSource total).Index ≃ (Qubits (before + (active + later))).Index :=
  @chronologicalCutCoordinates (Nat.add scalarWidth 4) capacity position

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
