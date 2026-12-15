/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Algorithm.ExecutionState

/-!
# Selected unitaries and classical equality decisions

A unitary selected by an updated classical label acts on each original block
using that label. Different equality-decision implementations in the two
classical pushforwards give the same complete quantum state.
-/

namespace QuantumAlg.ExecutionState

/-- Moving a selected unitary across a classical update is independent of equality decisions. -/
public lemma applyUnitary_mapClassical_instances
    {C D : Type} [Fintype C] [Fintype D] {R : Register}
    {first result : DecidableEq D} (state : ExecutionState C R)
    (update : C → D) (operator : D → UnitaryOperator R) :
    (@mapClassical C D _ _ R first state update).applyUnitary operator =
      @mapClassical C D _ _ R result
        (state.applyUnitary fun value => operator (update value)) update :=
  (@applyUnitary_mapClassical C D _ _ R first state update operator).trans
    (executionState_mapClassical_congr (first := first) (second := result) _ rfl)

end QuantumAlg.ExecutionState
