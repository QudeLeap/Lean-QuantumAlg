/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Finish.Arithmetic

/-! # The finite exceptional query on an arbitrary bounded input -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

/-- The actual finite exceptional-query target is independent of quantum representation. -/
def exceptionalOutputWord (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (data : Finish.WordInputs params capacity) : Fin (2 ^ capacity) :=
  let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
    data.input data.numerator data.flags data.address
  let stages := queryStages params within stream highRemaining lowWidth bounded fits table 3 initial
  (QueryColumns.assignment (3 : Fin 6)).target.value stages.2.1.1

/-- The genuine finite target computation commutes with the full original seeded label. -/
lemma exceptionalOutputWord_label (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (data : Finish.WordInputs params capacity) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      data.input data.numerator data.flags data.address
    let stages := queryStages params within stream highRemaining lowWidth bounded fits table 3
      initial
    seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin data.input
        ((QueryColumns.assignment (3 : Fin 6)).target.value stages.2.1.1)
        data.flags data.address =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin data.input
        (exceptionalOutputWord params within stream highRemaining lowWidth bounded fits table data)
        data.flags data.address := rfl

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
