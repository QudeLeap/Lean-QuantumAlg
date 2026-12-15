/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Algorithm.ExecutionState
import all QuantumAlg.Core.Base.State.Density
import all QuantumAlg.Core.Base.Tensor.Certified
import all QuantumAlg.Core.Base.Tensor.Reference

/-!
# Actual classical records as supported identity-unitary records

The premise is the complete execution equation of the same circuit on every
joint state. Its quantum identity and all classical updates are consequently
preserved when composing with a supported quantum stage.
-/

namespace QuantumAlg.Circuit

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}

/-- A proved pure classical update contributes identity to the actual unitary composition. -/
lemma HasStoreUnitaryRecordOn.of_classical
    (allowed : Store ctx → Prop) (body : Circuit model ctx ctx allowAllocation)
    (record : Store ctx → Store ctx × body.Path) (environment : model.Environment)
    (actual : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
      body.execute environment Reference state = state.mapClassical (fun entry =>
        let next := record entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2))))) :
    HasStoreUnitaryRecordOn allowed body record (fun _ => 1) environment := by
  intro Reference History historyFinite state _
  have tensorIdentity : UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register)
      (1 : UnitaryOperator Reference) = 1 := by
    apply Subtype.ext
    rw [unitaryOperator_prodTensor_identity]
    exact Matrix.one_kronecker_one
  have identity : (state.applyUnitary fun _ =>
      UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register)
        (1 : UnitaryOperator Reference)) = state := by
    apply ExecutionState.ext
    intro entry
    change DensityOperator.applyUnitary _ (state.block entry) = state.block entry
    rw [tensorIdentity, DensityOperator.applyUnitary_one]
  unfold ExecutesStoreUnitaryRecord
  rw [identity]
  exact (actual Reference state).trans
    (ExecutionState.executionState_mapClassical_congr _ rfl)

end

end QuantumAlg.Circuit
