/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber.Path

/-!
# Complete original third-query paths in their physical result-word coordinates

These are the same actual measurement paths, with a proved bijection from
the finite result word. Every original path occurs exactly once. No gate,
quantum placement, numerical domain or acceptance condition is changed.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

variable {capacity : Nat} {ctx : RuntimeCtx .quantum} (source : Inputs capacity ctx)

/-- The original interpreter path named by its actual full result-word measurement. -/
def thirdOutcomePath {services : ClassicalOracleModel} (seed : Raw capacity)
    (outcome : Fin (2 ^ capacity)) : source.Outcome (services := services) 2 :=
  namedResultPath (oracles := .empty) (services := services)
    (source.parameters 2).physical (source.parameters 2).sameWires
    (source.parameters 2).frame.result (source.parameters 2).output seed outcome

/-- The word coordinates cover every original actual path exactly once. -/
lemma thirdOutcomePath_bijective {services : ClassicalOracleModel} (seed : Raw capacity) :
    Function.Bijective (thirdOutcomePath (services := services) source seed) :=
  namedResultPath_bijective (oracles := .empty) (services := services)
    (source.parameters 2).physical (source.parameters 2).sameWires
    (source.parameters 2).frame.result (source.parameters 2).frame.resultDistinct
    (source.parameters 2).output seed

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
