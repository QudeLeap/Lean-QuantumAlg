/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Code
import all QuantumAlg.Core.Execution.Composition.Identity
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-!
# Complete histories of the common measured arithmetic call

The actual prefix, full reset and arithmetic tail act successively on the real
intermediate quantum-classical states. Only chronological tuple parentheses
change in the returned history. The allocation-permission lift runs the same
reset child on the same actual Store and complete external reference.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call

noncomputable section

open Execution

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}
  {allowAllocation : Bool}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (layout : Layout encoding capacity ctx) (children : FixedChildren ctx services allowAllocation)

/-- Identity placement preserves the exact reset interpreter, including every actual outcome. -/
lemma reset_execute
    (environment : (Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (allowAllocation : Bool := true) :
    (reset (services := services) layout allowAllocation).execute environment Reference state =
      (layout.results.ownedReset (oracles := .empty) (services := services)
        layout.bank layout.physical layout.sameWires (layout.words .numerator)
        (wordDistinct layout .numerator) layout.resultPositions layout.resultPlacement).execute
        environment Reference state :=
  Circuit.execute_identity_embed _ environment Reference state

/-- Actual CQ composition retains Store, service state, reference correlations and all paths. -/
lemma code_execute (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (kind : Kind)
    (environment : (Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code layout children stream width bounded kind).execute environment Reference state =
      ((tail layout children stream width bounded kind).execute environment Reference
        ((reset (services := services) layout).execute environment Reference
          ((beforeReset layout children stream width bounded kind).execute environment Reference
            state))).mapHistory (fun history =>
              (history.1, (history.2.1.1.1,
                (history.2.1.1.2, (history.2.1.2, history.2.2))))) := by
  unfold code
  rw [Circuit.execute_seq, Circuit.execute_seq]
  simp only [reset_execute, State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  rfl

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
