/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.RuntimeModulus.Program
import all QuantumAlg.Core.Execution.Circuit.Allocation
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Trace.Boundary

/-!
# Actual product execution on complete correlated caller blocks

The code is the same native quantum list on the supplied physical systems.
No quantum operand becomes classical data. Every caller store, hidden state,
prior history and external reference block is retained. All live caller
storage remains charged; this lower interface supplies its zero history.
-/

namespace QuantumAlg.MAU.Multiplication.RuntimeModulus

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {n count : Nat} {ctx : RuntimeCtx .quantum}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  (physical : QubitLayout (encoding n count).width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)

/-- Every original primitive is placed on the corresponding actual caller qubit. -/
def nativeAt : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    (programList physical .empty (gates n count))

def code : Circuit (.quantum AlgorithmGate.model .empty operations services) ctx ctx false :=
  .unitary (nativeAt physical sameWires)

/-- This same physical primitive list realizes the complete label action without phase loss. -/
lemma physical_realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding n count)
      (programList physical .empty (gates n count)) environment (step n count) :=
  realizesList physical .empty (gates n count) environment

/-- Complete mixed and reference-correlated inputs undergo the actual product unitary. -/
lemma code_execute
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty
      operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code physical sameWires).execute environment Reference state =
      (state.applyUnitary fun _ => UnitaryOperator.prodTensor
        ((nativeAt physical sameWires).matrix environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical
          (fun entry => (entry.1, (entry.2.1, (entry.2.2, ())))) :=
  Circuit.execute_unitary environment state (nativeAt physical sameWires)

/-- Every original hidden/history block retains the full external reference matrix. -/
lemma code_block_matrix
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty
      operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (store : Store ctx) (hidden : services.HiddenState) (history : History) :
    (((code physical sameWires).execute environment Reference state).block
      (store, (hidden, (history, ())))).matrix =
        let operator := UnitaryOperator.prodTensor
          ((nativeAt physical sameWires).matrix environment.quantum)
          (1 : UnitaryOperator Reference)
        (operator : HilbertOperator (ctx.register.prod Reference)) *
          (state.block (store, (hidden, history))).matrix *
            (operator : HilbertOperator (ctx.register.prod Reference)).conjTranspose :=
  Circuit.circuit_execute_unitary_block_matrix environment state (nativeAt physical sameWires)
    store hidden history

lemma code_eventTrace (path : (code (operations := operations) (services := services)
    physical sameWires).Path) :
    (code physical sameWires).eventTrace path =
      (programList physical .empty (gates n count)).eventTrace operations services := by
  change (nativeAt physical sameWires).eventTrace operations services = _
  exact unitaryOfEqualWires_trace _ _ _ _ operations services

lemma code_peakResidentSpace
    (path : (code (operations := operations) (services := services) physical sameWires).Path) :
    (code physical sameWires).peakResidentSpace path = ctx.residentSpace :=
  Circuit.fixed_peakResidentSpace _ path

lemma code_peakAuxiliarySpace
    (path : (code (operations := operations) (services := services) physical sameWires).Path) :
    (code physical sameWires).peakAuxiliarySpace path = ctx.auxiliarySpace :=
  Circuit.fixed_peakAuxiliarySpace _ path

end

end QuantumAlg.MAU.Multiplication.RuntimeModulus
