/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Ports

/-! # A measured port reads one member of its actual retained result family -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window

private lemma ports_output_keys_avoid {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active) (keys : List StorageKey)
    (free : ∀ position : BitPosition totalBits, (ports.results position).key ∉ keys) :
    ∀ bit : Fin active, (ports.output bit).key ∉ keys :=
  fun bit => free (ports.stream, ports.position bit)

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
