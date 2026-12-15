/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Readout
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Record.Lift

/-! # The native inverse uses the actual Point return and retains the ordered whole-window path -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

private def complete_window_history {Hidden History First Middle Last : Type}
    (entry : Hidden × (((History × First) × Middle) × Last)) :
    Hidden × (History × (First × (Middle × Last))) :=
  (entry.1, (entry.2.1.1.1, (entry.2.1.1.2, (entry.2.1.2, entry.2.2))))

private lemma complete_window_readout_retag
    {ctx : RuntimeCtx .quantum} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    (first point last : Circuit (.quantum AlgorithmGate.model .empty operations services)
      ctx ctx true)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
      services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × ((History × first.Path) × point.Path))) :
    completeWindowReadout first point last environment Reference state =
      ((last.execute environment Reference state).mapHistory complete_window_history) := by
  unfold completeWindowReadout State.associateSequenceHistory complete_window_history
  exact State.mapHistory_comp _ _ _

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
