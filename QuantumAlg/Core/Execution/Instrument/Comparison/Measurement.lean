/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Comparison
import all QuantumAlg.Core.Execution.State.History
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-! # Compare the complete Store and identical readouts of two actual instruments -/

namespace QuantumAlg.Execution.Instrument

noncomputable section

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
  {leftAlloc rightAlloc : Bool} {Outcome : Type} [Fintype Outcome]
  {left : Circuit (.quantum gates oracles operations services) ctx ctx leftAlloc}
  {right : Circuit (.quantum gates oracles operations services) ctx ctx rightAlloc}
  {environment : (ExecutionModel.quantum gates oracles operations services).Environment}

/-- Outcome labels are read from the real paths of the two same-Store instruments. -/
lemma execute_measured_eq (first : Instrument left Outcome environment)
    (second : Instrument right Outcome environment)
    (firstOutcome : left.Path → Outcome) (secondOutcome : right.Path → Outcome)
    (readFirst : ∀ store outcome, firstOutcome (first.record store outcome).2 = outcome)
    (readSecond : ∀ store outcome, secondOutcome (second.record store outcome).2 = outcome)
    (same : ∀ store outcome, (first.record store outcome).1 = (second.record store outcome).1 ∧
      first.operator store outcome = second.operator store outcome)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    ((left.execute environment Reference state).mapHistory (fun entry =>
      (entry.1, (entry.2.1, firstOutcome entry.2.2)))) =
    ((right.execute environment Reference state).mapHistory (fun entry =>
      (entry.1, (entry.2.1, secondOutcome entry.2.2)))) := by
  let projectFirst : Store ctx × (services.HiddenState × (History × left.Path)) →
      Store ctx × (services.HiddenState × (History × Outcome)) :=
    fun entry => (entry.1, (entry.2.1, (entry.2.2.1, firstOutcome entry.2.2.2)))
  let projectSecond : Store ctx × (services.HiddenState × (History × right.Path)) →
      Store ctx × (services.HiddenState × (History × Outcome)) :=
    fun entry => (entry.1, (entry.2.1, (entry.2.2.1, secondOutcome entry.2.2.2)))
  have compared := execute_projected_eq first second Reference state projectFirst projectSecond
    (by
      intro entry outcome
      dsimp only [projectFirst, projectSecond, retainedRecord]
      rw [readFirst, readSecond, (same entry.1 outcome).1])
    (fun store outcome => (same store outcome).2)
  unfold State.mapHistory
  exact (ExecutionState.executionState_mapClassical_congr _ rfl).trans
    (compared.trans (ExecutionState.executionState_mapClassical_congr _ rfl))

end

end QuantumAlg.Execution.Instrument
