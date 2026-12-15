/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Outcome

/-! # The already checked original operator and record on their exact common outcome type -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
  {History : Type}

private abbrev PointInput := Store ctx × (services.HiddenState × History)

private abbrev CompletePointTailOutcome :=
  (source.Outcome (services := services) 3 × Unit) ×
    (source.Outcome (services := services) 4 × (source.Outcome (services := services) 5 × Unit))

private def literalPointTailRecord :
    PointInput (ctx := ctx) (services := services) (History := History) →
      CompletePointTailOutcome source (services := services) →
        Store ctx × (services.HiddenState × (History ×
          (Inputs.pointTailCode (services := services) physical source).Path)) :=
  @Inputs.pointTailRecord params capacity ctx physical source services History

private def literalPointOperator (environment : (Call.Control.model services).Environment)
    (Reference : Register) :
    PointInput (ctx := ctx) (services := services) (History := History) →
      CompletePointOutcome physical source (services := services) →
      HilbertOperator (ctx.register.prod Reference) :=
  @Inputs.pointCompleteOperator params capacity ctx physical source services environment
    History Reference

private def literalPointRecord :
    PointInput (ctx := ctx) (services := services) (History := History) →
      CompletePointOutcome physical source (services := services) →
        Store ctx × (services.HiddenState × (History ×
          (literalCompletePointCode (services := services) physical source).Path)) :=
  @Inputs.pointCompleteRecord params capacity ctx physical source services History

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
