/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Unitary

/-! # Actual sequential operator restoration with both chronological Store records retained -/

namespace QuantumAlg.Circuit

noncomputable section

open QuantumAlg Execution

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum} {allowAllocation : Bool}

/-- Cancellation concerns the actual intermediate Store; both real paid histories remain. -/
lemma execute_sequenceStoreUnitaryRecord_identity
    (first second : Circuit (.quantum gates oracles operations services) ctx ctx allowAllocation)
    (firstRecord : Store ctx → Store ctx × first.Path)
    (secondRecord : Store ctx → Store ctx × second.Path)
    (firstOperator secondOperator : Store ctx → UnitaryOperator ctx.register)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (firstEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      first.execute environment Reference state =
        (state.applyUnitary fun entry => UnitaryOperator.prodTensor (firstOperator entry.1)
          (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let result := firstRecord entry.1
            (result.1, (entry.2.1, (entry.2.2, result.2)))))
    (secondEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      second.execute environment Reference state =
        (state.applyUnitary fun entry => UnitaryOperator.prodTensor (secondOperator entry.1)
          (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let result := secondRecord entry.1
            (result.1, (entry.2.1, (entry.2.2, result.2)))))
    (cancel : ∀ store, secondOperator (firstRecord store).1 * firstOperator store = 1)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (first.seq second).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := sequenceStoreRecord first second firstRecord secondRecord entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  have executed := execute_sequenceStoreUnitaryRecord first second firstRecord secondRecord
    firstOperator secondOperator environment firstEquation secondEquation Reference state
  let update (entry : Store ctx × (services.HiddenState × History)) :
      Store ctx × (services.HiddenState × (History × (first.seq second).Path)) :=
    let result := sequenceStoreRecord first second firstRecord secondRecord entry.1
    (result.1, (entry.2.1, (entry.2.2, result.2)))
  have restored : state.applyUnitary (fun entry => UnitaryOperator.prodTensor
      (secondOperator (firstRecord entry.1).1 * firstOperator entry.1)
      (1 : UnitaryOperator Reference)) = state := by
    apply ExecutionState.ext
    intro entry
    rw [ExecutionState.applyUnitary_block, cancel]
    have tensorOne : UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register)
        (1 : UnitaryOperator Reference) = 1 := by
      apply Subtype.ext
      rw [unitaryOperator_prodTensor_identity]
      exact Matrix.one_kronecker_one
    rw [tensorOne, DensityOperator.applyUnitary_one]
  exact executed.trans
    (congrArg (fun current : State ctx Reference (services.HiddenState × History) =>
      current.mapClassical update) restored)

end

end QuantumAlg.Circuit
