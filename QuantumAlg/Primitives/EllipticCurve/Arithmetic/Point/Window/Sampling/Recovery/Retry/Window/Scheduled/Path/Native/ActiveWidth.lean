/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Prefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Source.Advance

/-! # The chronological cut and the native bank have the same active width -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Sampling

private lemma retry_native_cut_active_width (capacity scalarWidth : Nat)
    (position : ChronologicalPosition scalarWidth) :
    let total := Nat.add scalarWidth 4
    let cutoff := chronologicalIndex total position
    @windowSourceWidth total capacity position =
      seedActiveWidth (cutoff.queryHighRemaining capacity) (cutoff.queryLowWidth capacity) :=
  rfl

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
