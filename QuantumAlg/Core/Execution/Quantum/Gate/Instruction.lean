/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Quantum.Gate.Operands.Execution
import all QuantumAlg.Core.Execution.Interpret
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Execution.Time

/-!
# Actual execution and accounting of an operand-selected gate

One syntax node reads the existing operands and applies one native gate on
the declared physical qubit. The interpreted record supplies its event index.
-/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    {allowAllocation : Bool} {leftToken : Type} {numeratorWidth denominatorWidth : Nat}
    (application : gates.Operands ctx leftToken numeratorWidth denominatorWidth)

local notation "selectedGate" => Circuit.operandGate (oracles := oracles)
  (operations := operations) (classicalOracles := services)
  (allowAllocation := allowAllocation) application

/-- The interpreter executes the actual register-selected placed gate. -/
lemma execute_operandGate (environment : (ExecutionModel.quantum gates oracles
    operations services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (selectedGate).execute environment Reference state = application.execute state := rfl

/-- Every path emits the event of the same gate selected by its recorded operands. -/
lemma eventTrace_operandGate (path : (selectedGate).Path) :
    (selectedGate).eventTrace path = [.gate (gates.coordinate (application.label path))] :=
  GateModel.Operands.gateOperands_eventTrace application path

/-- The native gate takes one quantum step and keeps the entire live context. -/
lemma quantumTime_operandGate (path : (selectedGate).Path) :
    (selectedGate).quantumTime path = 1 := rfl

lemma visitedContexts_operandGate (path : (selectedGate).Path) :
    (selectedGate).visitedContexts path = [ctx] := rfl

lemma size_operandGate : (selectedGate).size = 1 := rfl

end

end QuantumAlg.Circuit
