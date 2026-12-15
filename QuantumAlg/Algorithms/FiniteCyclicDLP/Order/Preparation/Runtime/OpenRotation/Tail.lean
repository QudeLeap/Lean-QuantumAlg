/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.OpenRotation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Rotation
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Interpret.Laws

/-! # The original four consecutive native layers after the parallel first layer -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

noncomputable section

open Execution

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    {operations : ClassicalOpModel}
    (one : CInputRef ctx (.unsignedWord 1)) (denominator : CInputRef ctx (.unsignedWord width))
    (left right : Fin ctx.systemCount) (different : left ≠ right)
    (leftQubit : (ctx.quantumLayout.wire left).dimension = 2)
    (rightQubit : (ctx.quantumLayout.wire right).dimension = 2)

private abbrev OpenRotationModel (width : Nat) (oracles : OracleModel)
    (operations : ClassicalOpModel) :=
  ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 width) oracles operations

local notation "tailCode" => openRotationTail (oracles := oracles) (operations := operations)
  one denominator left right different leftQubit rightQubit
local notation "chosen" => rotationApplication one denominator 2 right rightQubit
local notation "oldCnot" => Gate.cnotAt ctx.quantumLayout oracles left right different
  leftQubit rightQubit
local notation "oldX" => Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp left leftQubit
local notation "fixedCnot" => AlgorithmGate.Ratio.includeWord
  (numeratorWidth := 1) (denominatorWidth := width) oldCnot
local notation "fixedX" => AlgorithmGate.Ratio.includeWord
  (numeratorWidth := 1) (denominatorWidth := width) oldX

/-- The only nontrivial path in the four-layer tail is the actual negative-half operand. -/
def openRotationTailRecord (store : Store ctx) : Store ctx × (tailCode).Path :=
  (store, ((), ((chosen).readWords store, ((), ()))))

/-- Multiplication follows the interpreter's chronological CNOT, rotation, CNOT, X. -/
def openRotationTailOperator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  (((fixedX).matrix environment * (fixedCnot).matrix environment) * (chosen).localOperator store) *
    (fixedCnot).matrix environment

private lemma nativeTailRecord (environment : (OpenRotationModel width oracles
    operations).Environment) (word : UnitaryCircuit (AlgorithmGate.Ratio.model 1 width) oracles
      ctx.quantumLayout) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (.unitary (allowAllocation := false) (operations := operations) word)
      (fun store => (store, by
        change Unit
        exact ())) (fun _ => word.matrix environment.quantum)
      environment Reference state := by
  unfold Circuit.ExecutesStoreUnitaryRecord
  rw [Circuit.execute_unitary]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The actual execution applies the full chronological product to every joint input block. -/
lemma openRotationTail_executeStoreUnitaryRecord
    (environment : (OpenRotationModel width oracles operations).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord tailCode
      (openRotationTailRecord (oracles := oracles) (operations := operations)
        one denominator left right different leftQubit rightQubit)
      (openRotationTailOperator one denominator left right different leftQubit rightQubit
        environment.quantum) environment Reference state := by
  let cnot : Circuit (OpenRotationModel width oracles operations) ctx ctx false :=
    .unitary fixedCnot
  let x : Circuit (OpenRotationModel width oracles operations) ctx ctx false := .unitary fixedX
  let half : Circuit (OpenRotationModel width oracles operations) ctx ctx false :=
    rotation one denominator 2 right rightQubit
  let cnotMatrix := (fixedCnot).matrix environment.quantum
  let xMatrix := (fixedX).matrix environment.quantum
  unfold Circuit.ExecutesStoreUnitaryRecord
  change (cnot.seq (half.seq (cnot.seq x))).execute environment Reference state = _
  refine Circuit.execute_sequenceStoreUnitaryRecord cnot (half.seq (cnot.seq x))
    (fun store => (store, ())) (fun store => (store, ((chosen).readWords store, ((), ()))))
    (fun _ => cnotMatrix) (fun store => (xMatrix * cnotMatrix) * (chosen).localOperator store)
    environment (nativeTailRecord environment fixedCnot) ?_ Reference state
  intro ref history historyFinite prior
  refine Circuit.execute_sequenceStoreUnitaryRecord half (cnot.seq x)
    (fun store => (store, (chosen).readWords store)) (fun store => (store, ((), ())))
    (chosen).localOperator (fun _ => xMatrix * cnotMatrix) environment
    (rotation_executeStoreUnitaryRecord (allowAllocation := false)
      one denominator 2 right rightQubit environment) ?_ ref prior
  intro innerRef innerHistory innerFinite input
  exact Circuit.execute_sequenceStoreUnitaryRecord cnot x (fun store => (store, ()))
    (fun store => (store, ())) (fun _ => cnotMatrix) (fun _ => xMatrix) environment
    (nativeTailRecord environment fixedCnot) (nativeTailRecord environment fixedX)
    innerRef input

/-- The actual four factors equal the original native matrices with the paid angle. -/
lemma openRotationTailOperator_eq_matrix
    (environment : oracles.Interpretation) (store : Store ctx) :
    let words := (chosen).readWords store
    let angle := AlgorithmGate.Ratio.angle words.1.val words.2.val
    openRotationTailOperator one denominator left right different leftQubit rightQubit
      environment store =
      (((oldX).matrix environment * (oldCnot).matrix environment) *
        (Gate.singleQubitAt ctx.quantumLayout oracles (rotYOp (-(angle / 2)))
          right rightQubit).matrix environment) * (oldCnot).matrix environment := by
  dsimp only [openRotationTailOperator]
  simp only [AlgorithmGate.Ratio.includeWord_matrix, GateModel.Operands.localOperator,
    rotationApplication_operator]
  rfl

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
