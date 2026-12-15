/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Sequence.Blocks.Full
import all QuantumAlg.Util.Logic.Ite

/-!
# Actual child records and operator products in point-operation chains

These are the record and matrix computations of the existing full-block
sequential interpreter law. The second child reads the first child's real
return, including its complete path and persistent hidden service state.
Concrete backends provide their already proved actual child equations
internally; no alternative execution operation or state is introduced.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Chain.Blocks

noncomputable section
open Execution
open scoped BigOperators
attribute [local instance] Classical.decEq
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum} {allowAllocation : Bool}
  {FirstOutcome SecondOutcome : Type}

/-- The actual two child records with only the interpreter's required path reassociation. -/
def sequenceRecord
    (first second : Circuit (.quantum gates oracles operations services) ctx ctx allowAllocation)
    (firstRecord : {History : Type} →
      Store ctx × (services.HiddenState × History) → FirstOutcome →
        Store ctx × (services.HiddenState × (History × first.Path)))
    (secondRecord : {History : Type} →
      Store ctx × (services.HiddenState × History) → SecondOutcome →
        Store ctx × (services.HiddenState × (History × second.Path)))
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (outcome : FirstOutcome × SecondOutcome) :
    Store ctx × (services.HiddenState × (History × (first.seq second).Path)) :=
  let next := secondRecord (firstRecord original outcome.1) outcome.2
  (next.1, (next.2.1, (next.2.2.1.1, (next.2.2.1.2, next.2.2.2))))

/-- The second real matrix reads the first return, before multiplying the first real matrix. -/
def sequenceOperator
    (first : Circuit (.quantum gates oracles operations services) ctx ctx allowAllocation)
    (firstRecord : {History : Type} →
      Store ctx × (services.HiddenState × History) → FirstOutcome →
        Store ctx × (services.HiddenState × (History × first.Path)))
    (firstOperator : {History : Type} → (Reference : Register) →
      Store ctx × (services.HiddenState × History) → FirstOutcome →
        HilbertOperator (ctx.register.prod Reference))
    (secondOperator : {History : Type} → (Reference : Register) →
      Store ctx × (services.HiddenState × History) → SecondOutcome →
        HilbertOperator (ctx.register.prod Reference))
    (Reference : Register) {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (outcome : FirstOutcome × SecondOutcome) : HilbertOperator (ctx.register.prod Reference) :=
  secondOperator Reference (firstRecord original outcome.1) outcome.2 *
    firstOperator Reference original outcome.1

/-- The existing actual sequential interpreter has exactly these complete recorded blocks. -/
lemma chain_sequence_blocks_actual [Fintype FirstOutcome] [Fintype SecondOutcome]
    (first second : Circuit (.quantum gates oracles operations services) ctx ctx allowAllocation)
    (firstRecord : {History : Type} →
      Store ctx × (services.HiddenState × History) → FirstOutcome →
        Store ctx × (services.HiddenState × (History × first.Path)))
    (secondRecord : {History : Type} →
      Store ctx × (services.HiddenState × History) → SecondOutcome →
        Store ctx × (services.HiddenState × (History × second.Path)))
    (firstOperator : {History : Type} → (Reference : Register) →
      Store ctx × (services.HiddenState × History) → FirstOutcome →
        HilbertOperator (ctx.register.prod Reference))
    (secondOperator : {History : Type} → (Reference : Register) →
      Store ctx × (services.HiddenState × History) → SecondOutcome →
        HilbertOperator (ctx.register.prod Reference))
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
        ∑ outcome : FirstOutcome × SecondOutcome,
          if sequenceRecord first second firstRecord secondRecord original outcome = result then
            sequenceOperator first firstRecord firstOperator secondOperator
                Reference original outcome * (state.block original).matrix *
              (sequenceOperator first firstRecord firstOperator secondOperator
                Reference original outcome).conjTranspose
          else 0 := by
  have actual := Instrument.CQ.execute_sequenceFullBlocks first second firstRecord secondRecord
    firstOperator secondOperator environment
    (by
      intro nextReference nextHistory nextFinite nextState nextResult
      refine (firstEquation nextReference nextState nextResult).trans ?_
      apply Finset.sum_congr rfl
      intro original _
      apply Finset.sum_congr rfl
      intro outcome _
      exact ite_decisions_irrel _ _ _ _)
    (by
      intro nextReference nextHistory nextFinite nextState nextResult
      refine (secondEquation nextReference nextState nextResult).trans ?_
      apply Finset.sum_congr rfl
      intro original _
      apply Finset.sum_congr rfl
      intro outcome _
      exact ite_decisions_irrel _ _ _ _) Reference state result
  refine actual.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro firstOutcome _
  apply Finset.sum_congr rfl
  intro secondOutcome _
  exact ite_decisions_irrel _ _ _ _

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Chain.Blocks
