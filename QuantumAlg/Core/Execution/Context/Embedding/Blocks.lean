/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.State.Blocks
import all QuantumAlg.Core.Execution.Composition.Laws
import all QuantumAlg.Core.Execution.Instrument.Reference

/-! # Complete raw matrix data for an unchanged false child at its actual placement -/

namespace QuantumAlg.ContextEmbedding
noncomputable section
open Execution
attribute [local instance] Classical.decEq

/-- Relabel only matrix coordinates; no density bound or child action is introduced. -/
def reindexBlocks {C : Type} {R S : Register} (basis : R.Index ≃ S.Index)
    (blocks : C → HilbertOperator R) : C → HilbertOperator S :=
  fun returned => (blocks returned).submatrix basis.symm basis.symm

lemma reindexBlocks_actual {C : Type} [Fintype C] {R S : Register}
    (state : ExecutionState C R) (basis : R.Index ≃ S.Index) :
    (fun returned => ((state.reindex basis).block returned).matrix) =
      reindexBlocks basis (fun original => (state.block original).matrix) := by
  funext returned
  ext row column
  exact ExecutionState.reindex_block_entry state basis returned row column

variable {model : ExecutionModel} {anchor inner : RuntimeCtx model.kind}

/-- The actual split retains the resident frame Store beside old History and all frame quanta
beside the external Reference. -/
def sourceInput (placement : ContextEmbedding anchor inner) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State inner Reference (model.HiddenState × History)) :
    State anchor (placement.frame.register.prod Reference)
      (model.HiddenState × (Store placement.frame × History)) :=
  (placement.split state).mapClassical (fun entry =>
    (entry.1, (entry.2.2.1, (entry.2.1, entry.2.2.2))))

/-- Join the two actual classical record maps, then restore the original physical coordinates. -/
def embeddedBlocks (placement : ContextEmbedding anchor inner)
    (body : Circuit model anchor anchor false) (Reference : Register)
    {History : Type} [Fintype History]
    (blocks : (Store anchor × (model.HiddenState × ((Store placement.frame × History) ×
      body.Path))) → HilbertOperator (anchor.register.prod (placement.frame.register.prod
        Reference))) :
    (Store inner × (model.HiddenState × (History × body.Path))) →
      HilbertOperator (inner.register.prod Reference) :=
  reindexBlocks (placement.referenceBasis Reference).symm
    (mapClassicalBlocks (placement.record (model.HiddenState × (History × body.Path))).symm
      (mapClassicalBlocks (fun entry : Store anchor ×
        (model.HiddenState × ((Store placement.frame × History) × body.Path)) =>
          (entry.1, (entry.2.2.1.1, (entry.2.1, (entry.2.2.1.2, entry.2.2.2))))) blocks))

/-- Only the actual decoded input is needed; every complete caller block is retained. -/
lemma embeddedBlocks_actual (placement : ContextEmbedding anchor inner)
    (body : Circuit model anchor anchor false) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State inner Reference (model.HiddenState × History))
    (blocks : (Store anchor × (model.HiddenState × ((Store placement.frame × History) ×
      body.Path))) → HilbertOperator (anchor.register.prod (placement.frame.register.prod
        Reference)))
    (bodyActual : (fun returned => ((body.execute environment
      (placement.frame.register.prod Reference) (sourceInput placement Reference state)).block
        returned).matrix) = blocks) :
    (fun returned => (((Circuit.embed (allowAllocation := true) placement body).execute
      environment Reference state).block returned).matrix) =
      embeddedBlocks placement body Reference blocks := by
  let finished := body.execute environment (placement.frame.register.prod Reference)
    (sourceInput placement Reference state)
  let arrange := fun entry : Store anchor ×
    (model.HiddenState × ((Store placement.frame × History) × body.Path)) =>
      (entry.1, (entry.2.2.1.1, (entry.2.1, (entry.2.2.1.2, entry.2.2.2))))
  let arranged := finished.mapClassical arrange
  let joined := arranged.mapClassical
    (placement.record (model.HiddenState × (History × body.Path))).symm
  have actual : (Circuit.embed (allowAllocation := true) placement body).execute
      environment Reference state = joined.reindex (placement.referenceBasis Reference).symm := by
    rw [Circuit.circuit_execute_embed]
    dsimp only [ContextEmbedding.join, joined, arranged, finished, arrange, sourceInput]
    apply congrArg (fun output : ExecutionState
      (Store inner × (model.HiddenState × (History × body.Path)))
      (anchor.register.prod (placement.frame.register.prod Reference)) =>
        output.reindex (placement.referenceBasis Reference).symm)
    apply Circuit.pushforward_congr
    apply Circuit.pushforward_congr
    apply congrArg (body.execute environment (placement.frame.register.prod Reference))
    exact Circuit.pushforward_congr rfl _
  refine (congrArg (fun output : State inner Reference
    (model.HiddenState × (History × body.Path)) =>
      fun returned => (output.block returned).matrix) actual).trans ?_
  refine (reindexBlocks_actual joined (placement.referenceBasis Reference).symm).trans ?_
  apply congrArg (reindexBlocks (placement.referenceBasis Reference).symm)
  refine (mapClassicalBlocks_actual arranged
    (placement.record (model.HiddenState × (History × body.Path))).symm).trans ?_
  apply congrArg (mapClassicalBlocks
    (placement.record (model.HiddenState × (History × body.Path))).symm)
  exact (mapClassicalBlocks_actual finished arrange).trans
    (congrArg (mapClassicalBlocks arrange) bodyActual)

end
end QuantumAlg.ContextEmbedding
