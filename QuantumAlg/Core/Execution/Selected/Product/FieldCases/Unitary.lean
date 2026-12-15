/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Algorithm.ExecutionState
import all QuantumAlg.Core.Execution.Classical.Branch
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases.Matrix
import all QuantumAlg.Core.Execution.Selected.Product.Tag
import all QuantumAlg.Core.Execution.Unitary.StoreFilter

/-! # Literal raw-input unitary dispatch on a complete actual Store -/

namespace QuantumAlg.Circuit.ProductFieldCases

open Execution ProductTag
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

private lemma zero_marginal {C : Type} [Fintype C] {R : Register} :
    (ExecutionState.zero : ExecutionState C R).quantumMarginal = DensityOperator.zero R := by
  apply DensityOperator.ext
  change (∑ entry : C, ((ExecutionState.zero : ExecutionState C R).block entry).matrix) = _
  simp only [ExecutionState.zero_block, DensityOperator.zero_matrix, Finset.sum_const_zero]

private lemma select_store {kind : ProblemKind} {ctx : RuntimeCtx kind} {shape : CShape}
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference History) (parameter : CInputRef ctx shape)
    (actual : Store ctx) (raw : shape.Value) :
    (state.selectClassical (fun entry => entry.1.read parameter) raw).filterClassical
        (fun entry => entry.1 = actual) =
      if actual.read parameter = raw then state.filterClassical (fun entry => entry.1 = actual)
      else ExecutionState.zero := by
  apply ExecutionState.ext
  intro entry
  by_cases placed : entry.1 = actual
  · by_cases chosen : actual.read parameter = raw
    · simp only [ExecutionState.filterClassical_block, ExecutionState.selectClassical_block,
        placed, chosen, ite_true]
    · simp only [ExecutionState.filterClassical_block, ExecutionState.selectClassical_block,
        placed, chosen, ite_true, ite_false, ExecutionState.zero_block]
  · by_cases chosen : actual.read parameter = raw
    · simp only [ExecutionState.filterClassical_block, placed, chosen, ite_true, ite_false]
    · simp only [ExecutionState.filterClassical_block, placed, chosen, ite_false,
        ExecutionState.zero_block]

variable {gates : GateModel} {oracles : OracleModel}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel}

local notation "QModel" => ExecutionModel.quantum gates oracles operations services

variable {ctx : RuntimeCtx .quantum} {allowAllocation : Bool} {width : Nat}

attribute [local irreducible] Circuit.execute ProductFieldCases.code

private lemma unitary_store_fiber {shape : CShape}
    (parameter : CInputRef ctx shape) (raw : shape.Value)
    (program : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) (original : Store ctx)
    (left right : (ctx.register.prod Reference).Index) :
    let code := Circuit.unitary (allowAllocation := allowAllocation)
      (operations := operations) (classicalOracles := services) program
    let fiber := state.selectClassical (fun entry => entry.1.read parameter) raw
    ((code.execute environment Reference fiber).filterClassical
      (fun entry => entry.1 = original)).quantumMarginal.matrix left right =
      if original.read parameter = raw then
        (DensityOperator.applyUnitary
          (UnitaryOperator.prodTensor (program.matrix environment.quantum)
            (1 : UnitaryOperator Reference))
          (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal).matrix
            left right
      else 0 := by
  intro code fiber
  have unitary := Circuit.unitary_store_filter (allowAllocation := allowAllocation)
    program environment fiber (fun store => store = original)
  refine (congrArg (fun density : DensityOperator (ctx.register.prod Reference) =>
    density.matrix left right) unitary).trans ?_
  have stored := select_store state parameter original raw
  change (DensityOperator.applyUnitary _
    ((fiber.filterClassical (fun entry => entry.1 = original)).quantumMarginal)).matrix
      left right = _
  rw [stored]
  by_cases chosen : original.read parameter = raw
  · simp only [chosen, ite_true]
  · simp only [chosen, ite_false, zero_marginal, DensityOperator.applyUnitary_matrix,
      DensityOperator.zero_matrix, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]

/-- At a fixed actual Store, the selected branch is exactly the unitary indexed by its word. -/
lemma unitary_store (parameter : CInputRef ctx (Parameter width))
    (program : Fin (2 ^ width) → UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) (original : Store ctx)
    (left right : (ctx.register.prod Reference).Index) :
    let arms : Fin (2 ^ width) → Circuit QModel ctx ctx allowAllocation := fun word =>
      .unitary (operations := operations) (classicalOracles := services) (program word)
    (((code parameter arms).execute environment Reference state).filterClassical
      (fun entry => entry.1 = original)).quantumMarginal.matrix left right =
      (DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor
          ((program (wordIndex (original.read parameter).first)).matrix environment.quantum)
          (1 : UnitaryOperator Reference))
        (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal).matrix
          left right := by
  intro arms
  let Raw := (Parameter width).Value
  let keep := (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal
  let observed (raw : Raw) :=
    (DensityOperator.applyUnitary
      (UnitaryOperator.prodTensor ((program (wordIndex raw.first)).matrix environment.quantum)
        (1 : UnitaryOperator Reference)) keep).matrix left right
  have sliced := store_matrix_fibers parameter arms environment Reference state
    (fun store => store = original) left right
  refine sliced.trans ?_
  calc
    _ = ∑ raw : Raw, if original.read parameter = raw then observed raw else 0 :=
      Finset.sum_congr rfl (fun raw _ => unitary_store_fiber (allowAllocation := allowAllocation)
        parameter raw (program (wordIndex raw.first)) environment Reference state original
        left right)
    _ = _ := by
      change (∑ raw : Raw, if original.read parameter = raw then observed raw else 0) =
        observed (original.read parameter)
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end

end QuantumAlg.Circuit.ProductFieldCases
