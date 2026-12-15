/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Selected.FiniteUnitary.Matrix
public import QuantumAlg.Core.Execution.Interpret
public import QuantumAlg.Core.Base.Tensor.Certified
import all QuantumAlg.Core.Execution.Classical.Branch

/-!
# Classical input fibers and stored unitary arms

Grouping blocks by the unchanged classical input preserves the full matrix on
the system and its external reference [dW19, qcnotes.tex:5405]. A circuit can
use that grouping when an existing finite selector decodes to the same input
on every store. The decoding indexes the stored arms at construction time.
-/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

variable {allowAllocation : Bool} {dimension : ℕ+}
  {gates : GateModel} {oracles : OracleModel}
  {operations : ClassicalOpModel} {classicalOracles : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {shape : CShape}

open Classical in
/-- Summing the conjugated input fibers counts each original block exactly once. -/
public lemma selectedUnitary_matrix_by_value
    (input : CInputRef ctx shape)
    (program : shape.Value → UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations classicalOracles).Environment)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State ctx Reference (classicalOracles.HiddenState × H)) :
    (∑ choice : shape.Value,
      ∑ entry : Store ctx × (classicalOracles.HiddenState × H),
        (DensityOperator.applyUnitary
          (UnitaryOperator.prodTensor ((program choice).matrix environment.quantum)
            (1 : UnitaryOperator Reference))
          (if entry.1.read input = choice then state.block entry else
            DensityOperator.zero _)).matrix) =
      ∑ entry : Store ctx × (classicalOracles.HiddenState × H),
        (DensityOperator.applyUnitary
          (UnitaryOperator.prodTensor ((program (entry.1.read input)).matrix environment.quantum)
            (1 : UnitaryOperator Reference)) (state.block entry)).matrix := by
  change (∑ choice : shape.Value,
    ∑ entry : Store ctx × (classicalOracles.HiddenState × H),
    (DensityOperator.applyUnitary
      (UnitaryOperator.prodTensor ((program choice).matrix environment.quantum)
        (1 : UnitaryOperator Reference))
      ((state.selectClassical (fun value => value.1.read input) choice).block entry)).matrix) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro entry _
  have selected (choice : shape.Value) :
      (DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor ((program choice).matrix environment.quantum)
          (1 : UnitaryOperator Reference))
        ((state.selectClassical (fun value => value.1.read input) choice).block entry)).matrix =
      if entry.1.read input = choice then
        (DensityOperator.applyUnitary
          (UnitaryOperator.prodTensor ((program choice).matrix environment.quantum)
            (1 : UnitaryOperator Reference))
          (state.block entry)).matrix else 0 := by
    rw [ExecutionState.selectClassical_block]
    by_cases equal : entry.1.read input = choice
    · simp only [equal, ite_true]
    · simp only [equal, ite_false, DensityOperator.applyUnitary_matrix,
        DensityOperator.zero_matrix, Matrix.mul_zero, Matrix.zero_mul]
  simp_rw [selected]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

open Classical in
/-- A finite selector reading the same value realizes the complete input partition. -/
public lemma selectedUnitary_matrix_of_selector
    (input : CInputRef ctx shape)
    (program : shape.Value → UnitaryCircuit gates oracles ctx.quantumLayout)
    (selector : CInputRef ctx (.finite dimension)) (decode : Fin dimension → shape.Value)
    (reads : ∀ store : Store ctx, decode (store.read selector).toFin = store.read input)
    (environment : (ExecutionModel.quantum gates oracles operations classicalOracles).Environment)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State ctx Reference (classicalOracles.HiddenState × H)) :
    ((finiteSelectedUnitary (allowAllocation := allowAllocation)
      selector (fun index => program (decode index))).execute environment Reference
        state).quantumMarginal.matrix =
    (∑ choice : shape.Value,
      ∑ entry : Store ctx × (classicalOracles.HiddenState × H),
        (DensityOperator.applyUnitary
          (UnitaryOperator.prodTensor ((program choice).matrix environment.quantum)
            (1 : UnitaryOperator Reference))
          (if entry.1.read input = choice then state.block entry else
            DensityOperator.zero _)).matrix) := by
  rw [selectedUnitary_matrix_by_value, finiteSelectedUnitary_quantumMarginal_matrix]
  simp only [reads]

end

end QuantumAlg.Circuit
