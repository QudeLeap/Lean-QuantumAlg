/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.NativeModel
public import QuantumAlg.Core.Execution.Circuit
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.NativeModel
import all QuantumAlg.Components.Gates.Construction
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Quantum.Gate.Instruction
import all QuantumAlg.Core.Execution.Quantum.Gate.Operands.Execution

/-! # Fixed rotation operands on the original physical wire

Only a paid runtime denominator and the stored word one reach this
instruction. Full, half and negative-half angles are model-owned modes.
-/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}

/-- The literal selected rotation at a fixed physical wire and mode. -/
def rotationApplication (one : CInputRef ctx (.unsignedWord 1))
    (denominator : CInputRef ctx (.unsignedWord width)) (mode : Fin 3)
    (target : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire target).dimension = 2) :
    (AlgorithmGate.Ratio.model 1 width).Operands ctx AlgorithmGate.Token 1 width where
  tokenType := rfl
  signature := AlgorithmGate.Ratio.ratio_right_signature
  numerator := one
  denominator := denominator
  mode := mode
  target := target
  qubit := qubit

/-- Apply one rotation from the already stored operands, with no control callback. -/
def rotation {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {allowAllocation : Bool}
    (one : CInputRef ctx (.unsignedWord 1))
    (denominator : CInputRef ctx (.unsignedWord width)) (mode : Fin 3)
    (target : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire target).dimension = 2) :
    Circuit (.quantum (AlgorithmGate.Ratio.model 1 width) oracles operations services)
      ctx ctx allowAllocation :=
  .operandGate (rotationApplication one denominator mode target qubit)

/-- The selected operand pair has the same placed matrix as the old literal angle. -/
lemma rotationApplication_operator (one : CInputRef ctx (.unsignedWord 1))
    (denominator : CInputRef ctx (.unsignedWord width)) (mode : Fin 3)
    (target : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire target).dimension = 2)
    (words : AlgorithmGate.Ratio.Words 1 width) :
    ((rotationApplication one denominator mode target qubit).application words).operator =
      (Gate.singleQubitApplication ctx.quantumLayout
        (rotYOp (AlgorithmGate.Ratio.modeAngle mode
          (AlgorithmGate.Ratio.angle words.1.val words.2.val))) target qubit).operator := by
  rfl

/-- The same fixed rotation gives a full record usable in a paid sequence. -/
lemma rotation_executeStoreUnitaryRecord {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {allowAllocation : Bool}
    (one : CInputRef ctx (.unsignedWord 1))
    (denominator : CInputRef ctx (.unsignedWord width)) (mode : Fin 3)
    (target : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire target).dimension = 2)
    (environment : (ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 width)
      oracles operations services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    let application := rotationApplication one denominator mode target qubit
    Circuit.ExecutesStoreUnitaryRecord
      (rotation (allowAllocation := allowAllocation) one denominator mode target qubit)
      (fun store => (store, by
        change Fin (2 ^ 1) × Fin (2 ^ width)
        exact application.readWords store)) application.localOperator
      environment Reference state := by
  dsimp only [Circuit.ExecutesStoreUnitaryRecord, rotation]
  rw [Circuit.execute_operandGate]
  unfold GateModel.Operands.execute
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
