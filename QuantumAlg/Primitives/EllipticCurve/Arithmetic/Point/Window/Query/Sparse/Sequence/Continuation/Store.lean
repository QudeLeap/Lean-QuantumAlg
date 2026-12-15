/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record

/-!
# Actual returned classical Stores of the original paid queries

The map is the original record's first projection, including every real
lookup, measurement and feedback write. Complete hidden state and History
remain in that same original retained record. No quantum State, proposition,
matrix or execution-certificate wrapper is introduced.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution

variable {capacity : Nat} {ctx : RuntimeCtx .quantum} (source : Inputs capacity ctx)
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
  {services : ClassicalOracleModel}

/-- Every actual query write is retained in this exact original record projection. -/
def queryReturnedStore (occurrence : Fin 6) (store : Store ctx)
    (path : source.Outcome (services := services) occurrence) : Store ctx :=
  (source.record params within (services := services) occurrence store path).1

/-- Original complete records retain their hidden state, History and this identical Store. -/
lemma query_retained_record_store {History : Type}
    (occurrence : Fin 6) (original : Store ctx × (services.HiddenState × History))
    (path : source.Outcome (services := services) occurrence) :
    (Instrument.retainedRecord (source.record params within (services := services) occurrence)
      original path).1 =
      source.queryReturnedStore params within occurrence original.1 path := rfl

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
