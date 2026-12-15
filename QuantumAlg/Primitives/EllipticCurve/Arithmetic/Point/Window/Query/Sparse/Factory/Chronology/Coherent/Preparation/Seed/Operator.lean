/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.FeedBlocks

/-! # Name the placed native Seed and selected feed on their common abstract register -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def nativeSeedFeedOperator {params : Arithmetic.Sparse.Parameters}
    {capacity total active : Nat} {ctx : RuntimeCtx .quantum} {S Rest : Register}
    (physical : Call.Sparse.Parameters params capacity ctx) (ports : Ports ctx total active)
    (partition : S.Index ≃ (Qubits active).Index × Rest.Index)
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
    (Reference : Register) : UnitaryOperator (ctx.register.prod (S.prod Reference)) :=
  selectedFeedOperator ports partition Reference *
    UnitaryOperator.prodTensor ((Seed.native physical).matrix environment.quantum)
      (1 : UnitaryOperator (S.prod Reference))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
