/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Basic
import all QuantumAlg.Core.Execution.Instrument.Remap

/-! # Actual instruments with the same retained outcome records and operators -/

namespace QuantumAlg.Execution.Instrument

noncomputable section

open scoped BigOperators

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
  {allocateFirst allocateSecond : Bool}
  {FirstOutcome SecondOutcome : Type} [Fintype FirstOutcome] [Fintype SecondOutcome]
  {first : Circuit (.quantum gates oracles operations services) ctx ctx allocateFirst}
  {second : Circuit (.quantum gates oracles operations services) ctx ctx allocateSecond}
  {environment : (ExecutionModel.quantum gates oracles operations services).Environment}

/-- A bijective change to the retained outcome name preserves all actual paths and blocks. -/
def onOutcomes (actual : Instrument first FirstOutcome environment)
    (outcomes : SecondOutcome ≃ FirstOutcome) : Instrument first SecondOutcome environment where
  record store outcome := actual.record store (outcomes outcome)
  operator store outcome := actual.operator store (outcomes outcome)
  blocks := by
    intro Reference History _ state result
    rw [actual.blocks Reference state result]
    apply Finset.sum_congr rfl
    intro entry _
    exact (Equiv.sum_comp outcomes _).symm

/-- Map the complete actual records and compare full output blocks on arbitrary input states. -/
lemma execute_projected_eq {Result : Type} [Fintype Result]
    (firstLaw : Instrument first FirstOutcome environment)
    (secondLaw : Instrument second FirstOutcome environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (projectFirst : Store ctx × (services.HiddenState × (History × first.Path)) → Result)
    (projectSecond : Store ctx × (services.HiddenState × (History × second.Path)) → Result)
    (sameRecord : ∀ entry outcome,
      projectFirst (retainedRecord (services := services) firstLaw.record entry outcome) =
        projectSecond (retainedRecord (services := services) secondLaw.record entry outcome))
    (sameOperator : ∀ store outcome, firstLaw.operator store outcome =
      secondLaw.operator store outcome) :
    ((first.execute environment Reference state).mapClassical projectFirst) =
      ((second.execute environment Reference state).mapClassical projectSecond) := by
  let branch (op : Store ctx → FirstOutcome → HilbertOperator ctx.register)
      (entry : Store ctx × (services.HiddenState × History)) (outcome : FirstOutcome) :=
    let matrix := referenceLift Reference (op entry.1 outcome)
    matrix * (state.block entry).matrix * matrix.conjTranspose
  apply ExecutionState.ext
  intro returned
  apply DensityOperator.ext
  rw [mapClassical_retained_matrix (first.execute environment Reference state)
    (retainedRecord (services := services) firstLaw.record) (branch firstLaw.operator)
    (firstLaw.blocks Reference state) projectFirst returned,
    mapClassical_retained_matrix (second.execute environment Reference state)
    (retainedRecord (services := services) secondLaw.record) (branch secondLaw.operator)
    (secondLaw.blocks Reference state) projectSecond returned]
  apply Finset.sum_congr rfl
  intro entry _
  apply Finset.sum_congr rfl
  intro outcome _
  rw [sameRecord entry outcome]
  unfold branch
  rw [sameOperator entry.1 outcome]

end

end QuantumAlg.Execution.Instrument
