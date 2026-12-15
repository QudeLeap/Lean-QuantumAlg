/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Execution

/-! # Complete retained CQ composition for two sequential circuits. -/

/-! # Actual CQ sequencing retains a complete second record and persistent hidden state. -/

namespace QuantumAlg.Execution.Instrument.CQ
open Execution
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {gates : GateModel}
  {ctx : RuntimeCtx .quantum} {allowAllocation : Bool}

lemma execute_sequenceFullBlocks {FirstOutcome SecondOutcome : Type}
    [Fintype FirstOutcome] [Fintype SecondOutcome]
    (first second : Circuit (.quantum gates oracles operations services) ctx ctx allowAllocation)
    (firstRecord : {History : Type} →
      Store ctx × (services.HiddenState × History) → FirstOutcome →
        Store ctx × (services.HiddenState × (History × first.Path)))
    (secondRecord : {History : Type} →
      Store ctx × (services.HiddenState × History) → SecondOutcome →
        Store ctx × (services.HiddenState × (History × second.Path)))
    (firstOperator : {History : Type} → (Reference : Register) →
      Store ctx × (services.HiddenState × History) → FirstOutcome →
        HilbertOperator (Register.prod ctx.register Reference))
    (secondOperator : {History : Type} → (Reference : Register) →
      Store ctx × (services.HiddenState × History) → SecondOutcome →
        HilbertOperator (Register.prod ctx.register Reference))
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (firstEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)) result,
      ((first.execute environment Reference state).block result).matrix =
        ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : FirstOutcome,
          if firstRecord original outcome = result then
            firstOperator Reference original outcome * (state.block original).matrix *
              (firstOperator Reference original outcome).conjTranspose
          else 0)
    (secondEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)) result,
      ((second.execute environment Reference state).block result).matrix =
        ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : SecondOutcome,
          if secondRecord original outcome = result then
            secondOperator Reference original outcome * (state.block original).matrix *
              (secondOperator Reference original outcome).conjTranspose
          else 0)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState × (History × (first.seq second).Path))) :
    (((first.seq second).execute environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ firstOutcome : FirstOutcome, ∑ secondOutcome : SecondOutcome,
          if (let next := secondRecord (firstRecord original firstOutcome) secondOutcome
              (next.1, (next.2.1, (next.2.2.1.1, (next.2.2.1.2, next.2.2.2))))) = result then
            (secondOperator Reference (firstRecord original firstOutcome)
                secondOutcome * firstOperator Reference original firstOutcome) *
              (state.block original).matrix *
              (secondOperator Reference (firstRecord original firstOutcome)
                secondOutcome * firstOperator Reference original firstOutcome).conjTranspose
          else 0 := by
  let middle := first.execute environment Reference state
  let final := second.execute environment Reference middle
  let wrap : Store ctx × (services.HiddenState × ((History × first.Path) × second.Path)) →
      Store ctx × (services.HiddenState × (History × (first.seq second).Path)) :=
    fun entry => (entry.1, (entry.2.1, (entry.2.2.1.1, (entry.2.2.1.2, entry.2.2.2))))
  have actual : (first.seq second).execute environment Reference state =
      final.mapClassical wrap := by
    rw [Circuit.execute_seq]
    exact ExecutionState.executionState_mapClassical_congr final rfl
  refine (congrArg (fun executed : State ctx Reference
    (services.HiddenState × (History × (first.seq second).Path)) =>
      (executed.block result).matrix) actual).trans ?_
  have remapped := mapClassical_retained_matrix final
    secondRecord
    (fun original outcome => secondOperator Reference original outcome *
      (middle.block original).matrix *
        (secondOperator Reference original outcome).conjTranspose)
    (by
      intro selected
      have proved := secondEquation Reference middle selected
      refine proved.trans ?_
      apply Finset.sum_congr rfl
      intro original _
      apply Finset.sum_congr rfl
      intro outcome _
      split_ifs <;> simp_all) wrap result
  refine remapped.trans ?_
  dsimp only [middle]
  simp_rw [firstEquation Reference state]
  have composed := composeRetainedBlocks firstRecord
    (fun original outcome =>
      wrap (secondRecord original outcome))
    (fun original outcome => firstOperator Reference original outcome *
      (state.block original).matrix * (firstOperator Reference original outcome).conjTranspose)
    (fun original outcome => secondOperator Reference original outcome) result
  simp only [wrap, Matrix.conjTranspose_mul, mul_assoc] at composed ⊢
  refine composed.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro firstOutcome _
  apply Finset.sum_congr rfl
  intro secondOutcome _
  split_ifs <;> rfl

end
end QuantumAlg.Execution.Instrument.CQ
