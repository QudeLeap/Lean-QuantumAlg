/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Cut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Weight.Witness

/-! # A paired original source frame for the same complete observation witness -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def paired_source_observation {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (width : Nat) (Reference : Register) {History : Type} [Fintype History] :=
  PLift.up (@chronological_source_observation ctx services width (PairedWindowSource width)
    Reference History ‹Fintype History›)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
