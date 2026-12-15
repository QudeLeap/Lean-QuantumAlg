/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Sequence.Blocks.Decisions
import all QuantumAlg.Core.Algorithm.ExecutionState.ThreeFibers

/-! # Actual complete CQ composition as three-fiber mixed-state matrix data

The established component contracts and actual decision family are unchanged.
The returned DATA retains every original label, both complete native outcome
domains and the full operator sandwich of the same actual state.
-/

namespace QuantumAlg.Execution.Instrument.CQ
open Execution
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {gates : GateModel}
  {ctx : RuntimeCtx .quantum} {allowAllocation : Bool}

lemma execute_sequenceFullThreeSandwichBlocks_of_second_decisions
    {FirstOutcome SecondOutcome : Type}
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
    (secondDecision : {History : Type} →
      (result : Store ctx × (services.HiddenState × (History × second.Path))) →
      (original : Store ctx × (services.HiddenState × History)) →
      (outcome : SecondOutcome) → Decidable (secondRecord original outcome = result))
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
          @ite (HilbertOperator (Register.prod ctx.register Reference))
            (secondRecord original outcome = result) (secondDecision result original outcome)
            (secondOperator Reference original outcome * (state.block original).matrix *
              (secondOperator Reference original outcome).conjTranspose) 0)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState × (History × (first.seq second).Path))) :
    (((first.seq second).execute environment Reference state).block result).matrix =
      ExecutionState.recordedThreeSandwichBlocks state
        (fun original firstOutcome secondOutcome =>
          let next := secondRecord (firstRecord original firstOutcome) secondOutcome
          (next.1, (next.2.1, (next.2.2.1.1, (next.2.2.1.2, next.2.2.2)))))
        (fun original firstOutcome secondOutcome =>
          secondOperator Reference (firstRecord original firstOutcome) secondOutcome *
            firstOperator Reference original firstOutcome) result := by
  have actual := execute_sequenceFullBlocks_of_second_decisions (services := services)
    (gates := gates) (oracles := oracles) (operations := operations) (ctx := ctx)
    (allowAllocation := allowAllocation) first second firstRecord secondRecord
    firstOperator secondOperator environment secondDecision firstEquation secondEquation
    Reference state result
  refine actual.trans ?_
  rw [ExecutionState.recordedThreeSandwichBlocks_apply]
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro firstOutcome _
  apply Finset.sum_congr rfl
  intro secondOutcome _
  split_ifs <;> rfl

end
end QuantumAlg.Execution.Instrument.CQ
