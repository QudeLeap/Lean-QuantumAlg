/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Control
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-!
# Two fixed unitary arms selected by an actual stored classical bit

The interpreter partitions the existing classical state without measuring its
quantum or reference registers. Each child is already stored in the syntax.
The complete sum path records the stored-bit choice and the selected native child.
-/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum} {allowAllocation : Bool}

private def fixedBitPart
    (whenTrue whenFalse : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (choice : Bool) (part : State ctx Reference (services.HiddenState × History)) :
    State ctx Reference (services.HiddenState × (History × (Unit ⊕ Unit))) :=
  match choice with
  | true =>
      ((Circuit.unitary (allowAllocation := allowAllocation) (operations := operations)
        (classicalOracles := services) whenTrue).execute environment Reference part).mapHistory
          (fun history => (history.1, (history.2.1, Sum.inl history.2.2)))
  | false =>
      ((Circuit.unitary (allowAllocation := allowAllocation) (operations := operations)
        (classicalOracles := services) whenFalse).execute environment Reference part).mapHistory
          (fun history => (history.1, (history.2.1, Sum.inr history.2.2)))

private lemma ifBitUnitary_block
    (input : CInputRef ctx .bit)
    (whenTrue whenFalse : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState × (History × (Unit ⊕ Unit)))) :
    (((Circuit.ifBit (model := .quantum gates oracles operations services)
      (pre := ctx) (post := ctx) (allowAllocation := allowAllocation)
      input
      (.unitary whenTrue) (.unitary whenFalse)).execute environment Reference state).block
        result).matrix =
      ∑ choice : Bool,
        ((fixedBitPart (allowAllocation := allowAllocation) whenTrue whenFalse environment
          choice (state.selectClassical
            (fun entry => (entry.1.read input).toBool) choice)).block
              result).matrix := rfl

/-- A stored classical bit executes one of two stored unitary programs on each full block. -/
lemma ifBitUnitary_execute
    (input : CInputRef ctx .bit)
    (whenTrue whenFalse : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (Circuit.ifBit (model := .quantum gates oracles operations services)
      (pre := ctx) (post := ctx) (allowAllocation := allowAllocation)
      input
      (.unitary whenTrue) (.unitary whenFalse)).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((if (entry.1.read input).toBool then whenTrue else whenFalse).matrix
          environment.quantum) (1 : UnitaryOperator Reference)).mapClassical
            (fun entry => (entry.1, (entry.2.1,
              (entry.2.2, if (entry.1.read input).toBool then Sum.inl ()
                else Sum.inr ())))) := by
  have partEquation (choice : Bool)
      (part : State ctx Reference (services.HiddenState × History)) :
      fixedBitPart (allowAllocation := allowAllocation) whenTrue whenFalse environment
          choice part =
        (part.applyUnitary fun _ => UnitaryOperator.prodTensor
          ((if choice then whenTrue else whenFalse).matrix environment.quantum)
          (1 : UnitaryOperator Reference)).mapClassical
            (fun entry => (entry.1, (entry.2.1,
              (entry.2.2, if choice then Sum.inl () else Sum.inr ())))) := by
    cases choice with
    | false =>
        simp only [fixedBitPart, execute_unitary, State.mapHistory]
        rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
        exact ExecutionState.executionState_mapClassical_congr _ rfl
    | true =>
        simp only [fixedBitPart, execute_unitary, State.mapHistory]
        rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
        exact ExecutionState.executionState_mapClassical_congr _ rfl
  apply ExecutionState.ext
  intro result
  apply DensityOperator.ext
  rw [ifBitUnitary_block]
  simp only [partEquation, ExecutionState.mapClassical_block_matrix,
    ExecutionState.applyUnitary_block]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro entry _
  rw [Finset.sum_eq_single ((entry.1.read input).toBool)]
  · simp only [ExecutionState.selectClassical_block, ite_true]
  · intro choice _ different
    rw [ExecutionState.selectClassical_block, ite_eq_right (Ne.symm different)]
    simp only [DensityOperator.applyUnitary_matrix, DensityOperator.zero_matrix,
      Matrix.mul_zero, Matrix.zero_mul, ite_self]
  · intro absent
    exact (absent (Finset.mem_univ _)).elim

end

end QuantumAlg.Circuit
