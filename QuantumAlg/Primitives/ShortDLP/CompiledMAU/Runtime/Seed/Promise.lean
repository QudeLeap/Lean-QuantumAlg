/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Basis.Seeded.Record
import all QuantumAlg.Core.Execution.Pure.Point

/-! # Selected pure seed from every complete supported state block -/

namespace QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma selectedSeed_promise {ctx : RuntimeCtx .quantum}
    {Reference : Register} {History : Type} [Fintype History]
    (seed : ctx.register.Index) (state : State ctx Reference History)
    (seeded : BasisSeeded.Holds seed state) (label : Store ctx × History)
    (selection : Finset (Fin ctx.systemCount)) :
    (StatePromise.pure (NormalizedVector.ket
      (ctx.quantumLayout.restrictSelectedBasis selection seed))).Holds
      (DensityOperator.observeSelection ctx.quantumLayout selection Reference
        (state.block label)) := by
  apply StatePromise.statePromise_pureKet_of_row_support
  intro row different column
  rw [DensityOperator.observeSelection_entry]
  apply Finset.sum_eq_zero
  intro reference _
  apply Finset.sum_eq_zero
  intro complement _
  apply BasisSeeded.block_entry_zero seed state seeded label _ _ reference reference
  intro supported
  apply different
  funext wire
  exact (ctx.quantumLayout.joinSelectedBasis_selected_value
    selection row complement wire).symm.trans
    (congrFun supported.1 wire.val)

end

end QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound
