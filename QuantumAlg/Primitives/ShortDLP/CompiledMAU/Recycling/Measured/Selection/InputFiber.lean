/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Basis.Seeded
import all QuantumAlg.Core.Execution.Classical.Branch
import all QuantumAlg.Core.Execution.Reference.Preservation
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Store.Blocks

/-! # Complete input-store fibers used by measured short-DLP selection -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.InputFiber

noncomputable section

open Execution
open scoped BigOperators

local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

lemma measuredSelection_input_matrix {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {shape : CShape} (input : CInputRef ctx shape) (value : shape.Value)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference History) (original : Store ctx) :
    ((state.selectClassical (fun entry => entry.1.read input) value).filterClassical
      (fun entry => entry.1 = original)).quantumMarginal.matrix =
      if original.read input = value then
        (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
      else 0 := by
  by_cases reads : original.read input = value
  · rw [ite_eq_left reads]
    have same :
        (state.selectClassical (fun entry => entry.1.read input) value).filterClassical
            (fun entry => entry.1 = original) =
          state.filterClassical (fun entry => entry.1 = original) := by
      apply ExecutionState.ext
      intro entry
      by_cases present : entry.1 = original
      · have selected : entry.1.read input = value := present.symm ▸ reads
        simp only [ExecutionState.filterClassical_block, ExecutionState.selectClassical_block,
          ite_eq_left present, ite_eq_left selected]
      · simp only [ExecutionState.filterClassical_block, ite_eq_right present]
    rw [same]
  · rw [ite_eq_right reads]
    have zero :
        (state.selectClassical (fun entry => entry.1.read input) value).filterClassical
            (fun entry => entry.1 = original) = ExecutionState.zero := by
      apply ExecutionState.ext
      intro entry
      by_cases present : entry.1 = original
      · have absent : entry.1.read input ≠ value := present.symm ▸ reads
        simp only [ExecutionState.filterClassical_block, ExecutionState.selectClassical_block,
          ite_eq_left present, ite_eq_right absent, ExecutionState.zero_block]
      · simp only [ExecutionState.filterClassical_block, ite_eq_right present,
          ExecutionState.zero_block]
    rw [zero]
    simp only [ExecutionState.quantumMarginal, ExecutionState.zero_block,
      DensityOperator.zero_matrix, Finset.sum_const_zero]

/-- Selecting a true stored-value fiber preserves its actual complete physical basis support. -/
lemma measuredSelection_seeded {kind : ProblemKind} {ctx : RuntimeCtx kind} {shape : CShape}
    (input : CInputRef ctx shape) (value : shape.Value) {Reference : Register}
    {History : Type} [Fintype History] (state : State ctx Reference History)
    (seed : ctx.register.Index) (seeded : BasisSeeded.Holds seed state) :
    BasisSeeded.Holds seed (state.selectClassical (fun entry => entry.1.read input) value) := by
  intro original left right leftRef rightRef
  have entries := measuredSelection_input_matrix input value state original
  by_cases reads : original.read input = value
  · rw [ite_eq_left reads] at entries
    exact (congrArg (fun matrix => matrix (left, leftRef) (right, rightRef)) entries).trans
      ((seeded original left right leftRef rightRef).trans
        (congrArg (fun coefficient : ℂ =>
          if left = seed ∧ right = seed then coefficient else 0)
          (congrArg (fun matrix => matrix (seed, leftRef) (seed, rightRef)) entries).symm))
  · rw [ite_eq_right reads] at entries
    rw [entries]
    simp only [Matrix.zero_apply, ite_self]

/-- The complete selected Store retains the original off-diagonal reference coefficient. -/
lemma measuredSelection_reference_entry {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {shape : CShape} (input : CInputRef ctx shape) (value : shape.Value)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference History) (original : Store ctx)
    (leftRef rightRef : Reference.Index) :
    ((state.selectClassical (fun entry => entry.1.read input) value).filterClassical
      (fun entry => entry.1 = original)).referenceMarginal.matrix leftRef rightRef =
      if original.read input = value then
        (state.filterClassical (fun entry => entry.1 = original)).referenceMarginal.matrix
          leftRef rightRef
      else 0 := by
  rw [ExecutionState.referenceMarginal_entry, ExecutionState.referenceMarginal_entry]
  simp only [measuredSelection_input_matrix, Matrix.ite_apply, Matrix.zero_apply]
  by_cases reads : original.read input = value <;>
    simp only [reads, ite_true, ite_false, Finset.sum_const_zero]

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.InputFiber
