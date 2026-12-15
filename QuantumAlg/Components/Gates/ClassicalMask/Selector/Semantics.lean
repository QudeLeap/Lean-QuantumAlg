/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Selector
public import QuantumAlg.Core.Execution.Interpret
import all QuantumAlg.Components.Gates.ClassicalMask.Selector
import all QuantumAlg.Core.Execution.Selected.Bit
import all QuantumAlg.Core.Execution.Selected.Conditional
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-!
# Complete execution of a stored correction selector

Each actual operand selects the same fixed X or identity matrix on every
classical block. The entire Store, service state and prior history are retained,
including arbitrary external reference correlations and subnormalized mass.
-/

namespace QuantumAlg.Gate.ClassicalMask.Selector

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

open scoped Classical in
/-- Both stored operand forms have the same complete selected-unitary execution law. -/
public lemma selector_execute {ctx : RuntimeCtx .quantum} (selector : Selector ctx)
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (selector.code wire qubit oracles operations services).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((if selector.isSet entry.1 then
          Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp wire qubit
          else UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout).matrix
            environment.quantum) (1 : UnitaryOperator Reference)).mapClassical
        (fun entry => (entry.1, (entry.2.1,
          (entry.2.2, selector.selectedPath wire qubit oracles operations services entry.1)))) := by
  cases selector with
  | bit input =>
      exact (Circuit.ifBitUnitary_execute (allowAllocation := false) input
        (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp wire qubit)
        (UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout)
        environment state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  | outcome input =>
      exact (Circuit.ifOutcomeUnitary_execute (allowAllocation := false) input 1
        (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp wire qubit)
        (UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout)
        environment state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)

end

end QuantumAlg.Gate.ClassicalMask.Selector
