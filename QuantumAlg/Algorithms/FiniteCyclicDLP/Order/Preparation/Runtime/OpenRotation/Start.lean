/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.OpenRotation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Rotation
import all QuantumAlg.Components.Gates.SingleQubit.Embedding
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Parallel
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Context.Embedding.Framing
import all QuantumAlg.Core.Execution.Context.Embedding.Union
import all QuantumAlg.Core.Execution.Interpret.Laws

/-! # The complete record of the actual parallel first layer -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

noncomputable section

open Execution

variable {control target : RuntimeCtx .quantum} {width : Nat}
    {oracles : OracleModel} {operations : ClassicalOpModel}
    (separate : RuntimeCtx.StorageDisjoint control target)
    (one : CInputRef target (.unsignedWord 1))
    (denominator : CInputRef target (.unsignedWord width))
    (controlWire : Fin control.systemCount) (targetWire : Fin target.systemCount)
    (controlQubit : (control.quantumLayout.wire controlWire).dimension = 2)
    (targetQubit : (target.quantumLayout.wire targetWire).dimension = 2)

local notation "pairCtx" => control.disjointUnion target separate
local notation "leftPlacement" => ContextEmbedding.alongUnion control target separate
local notation "rightPlacement" => ContextEmbedding.alongUnionRight control target separate
local notation "firstX" => AlgorithmGate.Ratio.includeWord
  (numeratorWidth := 1) (denominatorWidth := width)
  (Gate.singleQubitAt control.quantumLayout oracles Gate.XOp controlWire controlQubit)
local notation "chosen" => rotationApplication one denominator 1 targetWire targetQubit
local notation "firstLayer" => openRotationStart (oracles := oracles) (operations := operations)
  separate one denominator controlWire targetWire controlQubit targetQubit

/-- The left child records its native unit path and the right child records its actual operands. -/
def openRotationStartRecord (store : Store pairCtx) :
    Store pairCtx × (firstLayer).Path :=
  (store, ((), (chosen).readWords ((rightPlacement).store store).1))

/-- Both factors act at their real placements in the original pair context. -/
def openRotationStartOperator (environment : oracles.Interpretation) (store : Store pairCtx) :
    UnitaryOperator (pairCtx).register :=
  (rightPlacement).liftUnitary ((chosen).localOperator ((rightPlacement).store store).1) *
    (leftPlacement).liftUnitary ((firstX).matrix environment)

/-- The parallel layer has the stated complete record for arbitrary correlated input. -/
lemma openRotationStart_executeStoreUnitaryRecord
    (environment : (ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 width)
      oracles operations).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State pairCtx Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord firstLayer
      (openRotationStartRecord (oracles := oracles) (operations := operations) separate
        one denominator controlWire targetWire controlQubit targetQubit)
      (openRotationStartOperator separate one denominator controlWire targetWire
        controlQubit targetQubit environment.quantum) environment Reference state := by
  let join := ClassicalOracleModel.ServiceJoin.emptyJoin
  refine Circuit.execute_parallelStoreUnitaryRecord join separate (.unitary firstX)
    (rotation one denominator 1 targetWire targetQubit) (fun _ => by
      change Unit
      exact ())
    (fun store => by
      change Fin (2 ^ 1) × Fin (2 ^ width)
      exact (chosen).readWords store) (fun _ => (firstX).matrix environment.quantum)
    (chosen).localOperator environment ?_ ?_ Reference state
  · intro ref history historyFinite prior
    refine (Circuit.execute_unitary (allowAllocation := false) (Reference := ref)
      ⟨environment.quantum, join.interpretationLeft environment.classical⟩ prior firstX).trans ?_
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  · intro ref history historyFinite prior
    have actual := rotation_executeStoreUnitaryRecord (allowAllocation := false)
      one denominator 1 targetWire targetQubit
      ⟨environment.quantum, join.interpretationRight environment.classical⟩ ref prior
    unfold Circuit.ExecutesStoreUnitaryRecord at actual
    exact actual.trans (ExecutionState.executionState_mapClassical_congr _ rfl)

private lemma positiveHalf_matrix (environment : oracles.Interpretation)
    (store : Store target) :
    let words := (chosen).readWords store
    let angle := AlgorithmGate.Ratio.angle words.1.val words.2.val
    (chosen).localOperator store =
      (Gate.singleQubitAt target.quantumLayout oracles (rotYOp (angle / 2))
        targetWire targetQubit).matrix environment := by
  dsimp only [GateModel.Operands.localOperator]
  exact rotationApplication_operator one denominator 1 targetWire targetQubit
    ((chosen).readWords store)

/-- The first layer acts by the X and positive half rotation on their actual caller wires. -/
lemma openRotationStartOperator_eq_matrix (environment : oracles.Interpretation)
    (store : Store pairCtx) :
    let words := (chosen).readWords ((rightPlacement).store store).1
    let angle := AlgorithmGate.Ratio.angle words.1.val words.2.val
    openRotationStartOperator separate one denominator controlWire targetWire controlQubit
      targetQubit environment store =
      (Gate.singleQubitAt (pairCtx).quantumLayout oracles (rotYOp (angle / 2))
        ((rightPlacement).position targetWire)
        (((rightPlacement).contextEmbedding_position_dimension targetWire).trans targetQubit)
          ).matrix environment *
      (Gate.singleQubitAt (pairCtx).quantumLayout oracles Gate.XOp
        ((leftPlacement).position controlWire)
        (((leftPlacement).contextEmbedding_position_dimension controlWire).trans controlQubit)
          ).matrix environment := by
  dsimp only [openRotationStartOperator]
  let words := (chosen).readWords ((rightPlacement).store store).1
  let angle := AlgorithmGate.Ratio.angle words.1.val words.2.val
  have halfMatrix := positiveHalf_matrix one denominator targetWire targetQubit environment
    ((rightPlacement).store store).1
  dsimp only at halfMatrix
  rw [AlgorithmGate.Ratio.includeWord_matrix, halfMatrix]
  have rightMatrix := Gate.singleQubitAt_contextEmbedding_matrix rightPlacement oracles
    (rotYOp (angle / 2)) targetWire targetQubit environment
  have leftMatrix := Gate.singleQubitAt_contextEmbedding_matrix leftPlacement oracles
    Gate.XOp controlWire controlQubit environment
  exact congrArg₂ (· * ·) rightMatrix leftMatrix

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
