/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Sequence.Blocks.Full

/-! # Complete CQ composition with an actual second-component decision family

The second component may use any decisions for its original returned-record
equalities. Decision normalization takes place at the abstract composition
boundary and preserves the complete retained states and both native paths.
-/

namespace QuantumAlg.Execution.Instrument.CQ
open Execution
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {gates : GateModel}
  {ctx : RuntimeCtx .quantum} {allowAllocation : Bool}

lemma execute_sequenceFullBlocks_of_second_decisions {FirstOutcome SecondOutcome : Type}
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
  exact execute_sequenceFullBlocks (services := services) (gates := gates)
    (oracles := oracles) (operations := operations) (ctx := ctx)
    (allowAllocation := allowAllocation) first second firstRecord secondRecord
    firstOperator secondOperator environment firstEquation
    (by
      intro Reference History finite state result
      have actual := secondEquation Reference state result
      refine actual.trans ?_
      apply Finset.sum_congr rfl
      intro original _
      apply Finset.sum_congr rfl
      intro outcome _
      split_ifs <;> rfl)
    Reference state result

end
end QuantumAlg.Execution.Instrument.CQ
