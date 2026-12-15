/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Backend
import all QuantumAlg.Core.Base.UnitaryCircuit.Size
import Lean.Elab.Tactic.Omega

/-! # Assemble the static size of a three-part query from its component sizes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.QueryColumns
namespace Backend

private lemma three_unitary_query_size (total first placed middle last duration : Nat)
    (sequence : total = 1 + first + (1 + placed + last))
    (placement : placed = 2 + middle) (query : middle = 2 * duration + 2) :
    total = 6 + first + 2 * duration + last := by
  omega

attribute [local irreducible] UnitaryCircuit.size body pointBody

/-- Combine the measured word size, placement overhead, and both enables of the same query. -/
lemma body_size_of_components {pointWidth windowWidth : Nat}
    (selected : Backend pointWidth windowWidth)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6)
    (duration : Nat)
    (sequence : (selected.body stream width bounded occurrence).size =
      1 + (selected.enable stream width bounded).size +
        (1 + (selected.place stream (selected.pointBody occurrence)).size +
          (selected.inverseEnable stream width bounded).size))
    (placement : (selected.place stream (selected.pointBody occurrence)).size =
      2 + (selected.pointBody occurrence).size)
    (coreSize : (selected.pointBody occurrence).size = 2 * duration + 2) :
    (selected.body stream width bounded occurrence).size =
      6 + (selected.enable stream width bounded).size + 2 * duration +
        (selected.inverseEnable stream width bounded).size :=
  three_unitary_query_size
    (selected.body stream width bounded occurrence).size
    (selected.enable stream width bounded).size
    (selected.place stream (selected.pointBody occurrence)).size
    (selected.pointBody occurrence).size
    (selected.inverseEnable stream width bounded).size duration sequence placement coreSize

end Backend
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.QueryColumns
