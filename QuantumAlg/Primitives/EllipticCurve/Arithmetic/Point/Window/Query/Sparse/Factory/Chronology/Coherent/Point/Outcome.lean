/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Complete
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data

/-! # Literal complete Point outcome type and code -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)

private abbrev CompletePointOutcome :=
  ((((source.Outcome (services := services) 0 × source.Outcome (services := services) 1) ×
    Call.ResetOutcome (services := services) physical.frame) ×
    source.Outcome (services := services) 2) ×
    (Unit × (Unit × ((Unit × Call.ResetOutcome (services := services) physical.frame) × Unit)))) ×
    ((source.Outcome (services := services) 3 × Unit) ×
      (source.Outcome (services := services) 4 × (source.Outcome (services := services) 5 × Unit)))

private def literalCompletePointCode : Circuit (Call.Control.model services) ctx ctx false :=
  ((((source.clearedDivisionCode physical (services := services)).seq
    (source.code params physical.within (services := services) 2)).seq
      (Inputs.enabledSquareCallCode (services := services) physical)).seq
        (Inputs.pointTailCode (services := services) physical source))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
