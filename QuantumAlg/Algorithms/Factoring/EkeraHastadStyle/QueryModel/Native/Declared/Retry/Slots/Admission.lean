/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Slots.State
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-! # Positive-block caller admission through actual retry-cell allocation -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Slots

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The real selector retentions preserve a predicate on the earlier caller read. -/
lemma allocate_admitted {model : ExecutionModel} (ctx : RuntimeCtx model.kind) (width : Nat)
    {shape : CShape} (input : CInputRef ctx shape) (valid : shape.Value → Prop)
    (environment : model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (before : ∀ entry, 0 < (state.block entry).mass → valid (entry.1.read input)) :
    let allocate := Native.Retry.Slots.allocate (model := model) ctx width
    ∀ entry, 0 < ((allocate.execute environment Reference state).block entry).mass →
      valid (entry.1.read (liftInput ctx width input)) := by
  intro allocate entry active
  let push : Store ctx × (model.HiddenState × History) →
      Store (Native.Retry.Slots.context ctx width) ×
        (model.HiddenState × (History × (Unit × (Unit × Unit)))) :=
    fun original => (pushStore ctx width original.1,
      (original.2.1, (original.2.2, ((), ((), ())))))
  have stamped : allocate.execute environment Reference state = state.mapClassical push :=
    allocate_execute ctx width Reference state (environment := environment)
  rw [stamped] at active
  obtain ⟨original, prior, positive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state push entry).mp active
  have same := congrArg (fun record => record.1.read (liftInput ctx width input)) prior
  have reads : (push original).1.read (liftInput ctx width input) = original.1.read input :=
    read ctx width original.1 input
  exact (same.symm.trans reads).symm ▸ before original positive

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Slots
