/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Start
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Reusable.Density
import all QuantumAlg.Core.Execution.Basis.Seeded.Local

/-! # The real paid calibration retains the prepared bank and entire reference -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

/-- The paid integer calibration updates actual classical fields and leaves the same local seed. -/
lemma retry_into_seeded {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    [BitWord.Selected (.quantum gates oracles operations services)]
    {ctx : RuntimeCtx .quantum} {width phaseWidth : Nat}
    (order : CInputRef ctx (.unsignedWord (width + 1)))
    (frame : RetryController.Frame ctx width phaseWidth)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) (seed : ctx.register.Index)
    (started : BasisSeeded.Holds seed state) (normalized : state.IsNormalized) :
    let controller := RetryController.into
      (model := .quantum gates oracles operations services) order frame
    BasisSeeded.Holds seed (controller.execute environment Reference state) := by
  let code := RetryController.into (model := .quantum gates oracles operations services) order frame
  let final := code.execute environment Reference state
  have marginal : final.quantumMarginal = state.quantumMarginal := by
    unfold final code
    rw [RetryController.into_execute, ExecutionState.mapClassical_quantumMarginal]
  apply Reusable.seeded_of_pure final seed
  have localDensity := BasisSeeded.basisSeeded_localDensity state seed started normalized
  have mass : (DensityOperator.ofPure (NormalizedVector.ket (R := ctx.register) seed)).mass =
      1 := by
    rw [← localDensity, DensityOperator.marginalLeft_mass, ExecutionState.quantumMarginal_mass]
    exact normalized
  rw [marginal, localDensity]
  change (DensityOperator.ofPure (NormalizedVector.ket seed)).matrix =
    (DensityOperator.ofPure (NormalizedVector.ket seed)).mass • _
  rw [mass, one_smul]

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
