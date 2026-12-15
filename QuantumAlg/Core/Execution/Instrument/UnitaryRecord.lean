/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Basic
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Base.Tensor.Certified

/-! # Deterministic unitary Store records give their full actual instrument -/

namespace QuantumAlg.Execution.Instrument

noncomputable section

open scoped BigOperators

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

private lemma unitaryTensor_referenceLift {Local Reference : Register}
    (operator : UnitaryOperator Local) :
    (UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference) :
      HilbertOperator (Local.prod Reference)) = referenceLift Reference
        (operator : HilbertOperator Local) := by
  rw [unitaryOperator_prodTensor_identity]
  ext row column
  rw [Matrix.kronecker_apply]
  by_cases same : row.2 = column.2
  · simp only [referenceLift, Matrix.one_apply, ite_eq_left same]
  · simp only [referenceLift, Matrix.one_apply, ite_eq_right same]

variable {ctx : RuntimeCtx .quantum} {gates : GateModel} {oracles : OracleModel}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel} {allowAllocation : Bool}

/-- A proved actual deterministic record supplies one complete unitary branch for each Store. -/
def ofUnitaryRecord
    (code : Circuit (.quantum gates oracles operations services) ctx ctx allowAllocation)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (record : Store ctx → Store ctx × code.Path)
    (operator : Store ctx → UnitaryOperator ctx.register)
    (actual : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord code record operator environment Reference state) :
    Instrument code Unit environment where
  record store _ := record store
  operator store _ := operator store
  blocks := by
    intro Reference History _ state result
    have checked := actual Reference state
    unfold Circuit.ExecutesStoreUnitaryRecord at checked
    rw [checked, ExecutionState.mapClassical_block_matrix]
    apply Finset.sum_congr rfl
    intro original _
    simp only [Fintype.sum_unique, ExecutionState.applyUnitary_block,
      DensityOperator.applyUnitary_matrix, unitaryTensor_referenceLift]
    rfl

end

end QuantumAlg.Execution.Instrument
