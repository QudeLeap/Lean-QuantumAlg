/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Execution
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-! # Complete native unitary states and their retained CQ blocks. -/

/-! # Genuine full native state data appends its actual Unit path after the unitary action. -/

namespace QuantumAlg.Execution.Instrument.CQ
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

def nativeState {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (program : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    State ctx Reference (services.HiddenState × (History × Unit)) :=
  (state.applyUnitary fun _ =>
    UnitaryOperator.prodTensor (program.matrix environment.quantum)
      (1 : UnitaryOperator Reference)).mapClassical
        (fun entry => (entry.1, (entry.2.1, (entry.2.2, ()))))

lemma nativeState_actual {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    {allowAllocation : Bool} (program : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (Circuit.unitary (allowAllocation := allowAllocation) (operations := operations)
      (classicalOracles := services) program).execute environment Reference state =
        nativeState program environment Reference state :=
  Circuit.execute_unitary environment state program

/-- The actual native instruction contributes its unique Unit path to each retained block. -/
lemma native_retained_block_matrix {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} {allowAllocation : Bool}
    (program : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState × (History × Unit))) :
    ((((Circuit.unitary (allowAllocation := allowAllocation) (operations := operations)
      (classicalOracles := services) program).execute environment Reference state).block
        result).matrix) =
      ∑ original : Store ctx × (services.HiddenState × History), ∑ (_ : Unit),
        if Instrument.retainedRecord (services := services)
            (fun store (_ : Unit) => (store, ())) original () = result then
          (UnitaryOperator.prodTensor (program.matrix environment.quantum)
              (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
            (state.block original).matrix *
            (UnitaryOperator.prodTensor (program.matrix environment.quantum)
              (1 : UnitaryOperator Reference) : HilbertOperator
                (ctx.register.prod Reference)).conjTranspose
        else 0 := by
  rcases result with ⟨store, hidden, history, path⟩
  cases path
  rw [Circuit.execute_unitary_block_matrix]
  simp only [Fintype.sum_unique]
  symm
  refine (Finset.sum_eq_single (store, (hidden, history)) ?_ ?_).trans ?_
  · intro original _ different
    have absent : Instrument.retainedRecord (services := services)
        (fun store (_ : Unit) => (store, ())) original () ≠
          (store, (hidden, (history, ()))) := by
      intro same
      apply different
      exact congrArg (fun entry : Store ctx × (services.HiddenState × (History × Unit)) =>
        (entry.1, (entry.2.1, entry.2.2.1))) same
    exact ite_eq_right absent
  · intro absent
    exact False.elim (absent (Finset.mem_univ _))
  · exact ite_eq_left rfl

end
end QuantumAlg.Execution.Instrument.CQ

/-! # Every genuine native Unit path retains its original complete input block. -/

namespace QuantumAlg.Execution.Instrument.CQ
noncomputable section

lemma nativeState_block {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum}
    (program : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (record : Store ctx × (services.HiddenState × History)) :
    (nativeState program environment Reference state).block
      (record.1, (record.2.1, (record.2.2, ()))) =
      DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor (program.matrix environment.quantum)
          (1 : UnitaryOperator Reference)) (state.block record) := by
  classical
  apply DensityOperator.ext
  unfold nativeState
  rw [ExecutionState.mapClassical_block_matrix]
  have same (entry : Store ctx × (services.HiddenState × History)) :
      (entry.1, (entry.2.1, (entry.2.2, ()))) =
        (record.1, (record.2.1, (record.2.2, ()))) ↔ entry = record := by
    simp only [Prod.mk.injEq, and_true]
    constructor
    · rintro ⟨first, second, third⟩
      exact Prod.ext first (Prod.ext second third)
    · intro equal
      subst entry
      exact ⟨rfl, rfl, rfl⟩
  simp_rw [same]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ExecutionState.applyUnitary_block]

lemma nativeState_two_block_matrix {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum}
    (first second : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (record : Store ctx × (services.HiddenState × History)) :
    let firstOperator := UnitaryOperator.prodTensor (first.matrix environment.quantum)
      (1 : UnitaryOperator Reference)
    let secondOperator := UnitaryOperator.prodTensor (second.matrix environment.quantum)
      (1 : UnitaryOperator Reference)
    ((nativeState second environment Reference
      (nativeState first environment Reference state)).block
      (record.1, (record.2.1, ((record.2.2, ()), ())))).matrix =
      ((secondOperator : HilbertOperator (ctx.register.prod Reference)) * firstOperator) *
        (state.block record).matrix *
        ((secondOperator : HilbertOperator (ctx.register.prod Reference)) *
          firstOperator).conjTranspose := by
  dsimp only
  rw [nativeState_block second environment Reference
    (nativeState first environment Reference state)
    (record.1, (record.2.1, (record.2.2, ()))),
    nativeState_block first environment Reference state record]
  simp only [DensityOperator.applyUnitary_matrix, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end
end QuantumAlg.Execution.Instrument.CQ
