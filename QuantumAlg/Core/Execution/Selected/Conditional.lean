/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Basis.Seeded
import all QuantumAlg.Core.Execution.MarginalLaws
import all QuantumAlg.Core.Execution.Control

/-!
# Two fixed unitary arms selected by an actual finite-result comparison

The interpreter partitions the existing classical state without measuring its
quantum or reference registers. Each child is already stored in the syntax.
The complete sum path records the comparison and the selected native child.
-/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum} {allowAllocation : Bool}
  {dimension : ℕ+}

private def fixedOutcomePart
    (whenEqual whenOther : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (choice : Bool) (part : State ctx Reference (services.HiddenState × History)) :
    State ctx Reference (services.HiddenState × (History × (Unit ⊕ Unit))) :=
  match choice with
  | true =>
      ((Circuit.unitary (allowAllocation := allowAllocation) (operations := operations)
        (classicalOracles := services) whenEqual).execute environment Reference part).mapHistory
          (fun history => (history.1, (history.2.1, Sum.inl history.2.2)))
  | false =>
      ((Circuit.unitary (allowAllocation := allowAllocation) (operations := operations)
        (classicalOracles := services) whenOther).execute environment Reference part).mapHistory
          (fun history => (history.1, (history.2.1, Sum.inr history.2.2)))

private lemma ifOutcomeUnitary_block
    (input : CInputRef ctx (.finite dimension)) (target : Fin dimension)
    (whenEqual whenOther : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState × (History × (Unit ⊕ Unit)))) :
    (((Circuit.ifOutcome (model := .quantum gates oracles operations services)
      (pre := ctx) (post := ctx) (allowAllocation := allowAllocation)
      (dimension := dimension) input target
      (.unitary whenEqual) (.unitary whenOther)).execute environment Reference state).block
        result).matrix =
      ∑ choice : Bool,
        ((fixedOutcomePart (allowAllocation := allowAllocation) whenEqual whenOther environment
          choice (state.selectClassical
            (fun entry => decide ((entry.1.read input).toFin = target)) choice)).block
              result).matrix := rfl

/-- A finite-result comparison executes one of two stored unitary programs on each full block. -/
lemma ifOutcomeUnitary_execute
    (input : CInputRef ctx (.finite dimension)) (target : Fin dimension)
    (whenEqual whenOther : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (Circuit.ifOutcome (model := .quantum gates oracles operations services)
      (pre := ctx) (post := ctx) (allowAllocation := allowAllocation)
      (dimension := dimension) input target
      (.unitary whenEqual) (.unitary whenOther)).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((if decide ((entry.1.read input).toFin = target) then whenEqual else whenOther).matrix
          environment.quantum) (1 : UnitaryOperator Reference)).mapClassical
            (fun entry => (entry.1, (entry.2.1,
              (entry.2.2, if decide ((entry.1.read input).toFin = target) then Sum.inl ()
                else Sum.inr ())))) := by
  have partEquation (choice : Bool)
      (part : State ctx Reference (services.HiddenState × History)) :
      fixedOutcomePart (allowAllocation := allowAllocation) whenEqual whenOther environment
          choice part =
        (part.applyUnitary fun _ => UnitaryOperator.prodTensor
          ((if choice then whenEqual else whenOther).matrix environment.quantum)
          (1 : UnitaryOperator Reference)).mapClassical
            (fun entry => (entry.1, (entry.2.1,
              (entry.2.2, if choice then Sum.inl () else Sum.inr ())))) := by
    cases choice with
    | false =>
        simp only [fixedOutcomePart, execute_unitary, State.mapHistory]
        rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
        exact ExecutionState.executionState_mapClassical_congr _ rfl
    | true =>
        simp only [fixedOutcomePart, execute_unitary, State.mapHistory]
        rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
        exact ExecutionState.executionState_mapClassical_congr _ rfl
  apply ExecutionState.ext
  intro result
  apply DensityOperator.ext
  rw [ifOutcomeUnitary_block]
  simp only [partEquation, ExecutionState.mapClassical_block_matrix,
    ExecutionState.applyUnitary_block]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro entry _
  rw [Finset.sum_eq_single (decide ((entry.1.read input).toFin = target))]
  · simp only [ExecutionState.selectClassical_block, ite_true]
  · intro choice _ different
    rw [ExecutionState.selectClassical_block, ite_eq_right (Ne.symm different)]
    simp only [DensityOperator.applyUnitary_matrix, DensityOperator.zero_matrix,
      Matrix.mul_zero, Matrix.zero_mul, ite_self]
  · intro absent
    exact (absent (Finset.mem_univ _)).elim

/-- One original store retains its whole reference-correlated block under its chosen fixed arm. -/
lemma ifOutcomeUnitary_store_matrix
    (input : CInputRef ctx (.finite dimension)) (target : Fin dimension)
    (whenEqual whenOther : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (original : Store ctx) :
    (ExecutionState.filterClassical
      ((Circuit.ifOutcome (model := .quantum gates oracles operations services)
      (pre := ctx) (post := ctx) (allowAllocation := allowAllocation)
      (dimension := dimension) input target
        (.unitary whenEqual) (.unitary whenOther)).execute environment Reference state)
          (fun entry => entry.1 = original)).quantumMarginal.matrix =
      (DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor
          ((if decide ((original.read input).toFin = target) then whenEqual else whenOther).matrix
            environment.quantum) (1 : UnitaryOperator Reference))
        (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal).matrix := by
  let code := Circuit.ifOutcome (model := .quantum gates oracles operations services)
      (pre := ctx) (post := ctx) (allowAllocation := allowAllocation)
      (dimension := dimension) input target
    (Circuit.unitary (operations := operations) (classicalOracles := services) whenEqual)
    (Circuit.unitary (operations := operations) (classicalOracles := services) whenOther)
  let update : Store ctx × (services.HiddenState × History) →
      Store ctx × (services.HiddenState × (History × (Unit ⊕ Unit))) :=
    fun entry => (entry.1, (entry.2.1,
      (entry.2.2, if decide ((entry.1.read input).toFin = target) then Sum.inl () else Sum.inr ())))
  let acted := state.applyUnitary fun entry => UnitaryOperator.prodTensor
    ((if decide ((entry.1.read input).toFin = target) then whenEqual else whenOther).matrix
      environment.quantum) (1 : UnitaryOperator Reference)
  have executed := congrArg
    (fun result : State ctx Reference (services.HiddenState × (History × (Unit ⊕ Unit))) =>
      ((result.mapClassical (fun entry => entry.1)).block original).matrix)
    (ifOutcomeUnitary_execute (allowAllocation := allowAllocation) input target
      whenEqual whenOther environment state)
  have composition := congrArg
    (fun result : ExecutionState (Store ctx) (Register.prod ctx.register Reference) =>
      (result.block original).matrix)
    (ExecutionState.executionState_mapClassical_comp_instances
      (middle := inferInstanceAs
        (DecidableEq (Store ctx × (services.HiddenState × (History × (Unit ⊕ Unit))))))
      (last := inferInstanceAs (DecidableEq (Store ctx)))
      (result := inferInstanceAs (DecidableEq (Store ctx)))
      acted update (fun entry => entry.1))
  refine (BasisSeeded.store_matrix (code.execute environment Reference state) original).symm.trans
    (executed.trans (composition.trans ?_))
  let part := state.filterClassical (fun entry => entry.1 = original)
  let chosen := UnitaryOperator.prodTensor
    ((if decide ((original.read input).toFin = target) then whenEqual else whenOther).matrix
      environment.quantum) (1 : UnitaryOperator Reference)
  have fixed :
      (∑ entry : Store ctx × (services.HiddenState × History),
        if entry.1 = original then (acted.block entry).matrix else 0) =
        ∑ entry : Store ctx × (services.HiddenState × History),
          (DensityOperator.applyUnitary chosen (part.block entry)).matrix := by
    apply Finset.sum_congr rfl
    intro entry _
    by_cases same : entry.1 = original
    · simp only [acted, ExecutionState.applyUnitary_block, part,
        ExecutionState.filterClassical_block, same, ite_true, chosen]
    · simp only [part, ExecutionState.filterClassical_block, same, ite_false,
        DensityOperator.applyUnitary_matrix, DensityOperator.zero_matrix,
        Matrix.mul_zero, Matrix.zero_mul]
  exact fixed.trans (congrArg DensityOperator.matrix
    (ExecutionState.fixedUnitary_quantumMarginal part chosen))

end

end QuantumAlg.Circuit
