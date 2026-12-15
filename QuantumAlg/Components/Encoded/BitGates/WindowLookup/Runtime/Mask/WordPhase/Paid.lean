/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Initialization
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Scope
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Selector
import all QuantumAlg.Core.Execution.Composition.Identity

/-! # Actual mask preparation and the recorded selector share one lexical scope -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase

open Execution ClassicalWorkspace RuntimeParity.Word

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {extra : Nat} {outer inner : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (scratch : Cells inner (Workspace.shapes extra)) (lift : Transport outer inner)
  (measured : CInputRef outer (.bits (extra + 3)))

def prepared (body : Circuit (Model .empty services) inner inner false) :
    Circuit (Model .empty services) inner inner :=
  (Workspace.setup scratch (lift.liftInput measured)).seq
    (.embed (ContextEmbedding.identity inner) body)

/-- The selected operator reads the initialized store and the record keeps both real paths. -/
lemma prepared_projects (distinct : scratch.Distinct)
    (separate : scratch.TransportSeparated lift)
    (same : outer.quantumWires = inner.quantumWires)
    {original : Circuit (Model .empty services) outer outer false}
    {body : Circuit (Model .empty services) inner inner false}
    (before : FixedLookup.RecordedLookup original) (after : FixedLookup.RecordedLookup body)
    (matchesOriginal : Carries same ((Workspace.regs scratch).Agreement lift measured)
      before after)
    (environment : (Model .empty services).Environment) :
    Projects environment (fun store => (before.record store).1)
      (before.operator environment.quantum) lift same (prepared scratch lift measured body) := by
  let init := Workspace.setup (services := services) scratch (lift.liftInput measured)
  let initial := Workspace.setupRecord (services := services) scratch (lift.liftInput measured)
  let child := Circuit.embed (allowAllocation := true) (ContextEmbedding.identity inner) body
  refine ⟨Circuit.sequenceStoreRecord init child initial after.record,
    fun store => after.operator environment.quantum (initial store).1, ?_, ?_⟩
  · intro Reference History _ state
    have executed : ∀ {History : Type} [Fintype History]
        (state : State inner Reference (services.HiddenState × History)),
        Circuit.ExecutesStoreUnitaryRecord body after.record (after.operator environment.quantum)
          environment Reference state := after.executes environment Reference
    unfold Circuit.ExecutesStoreUnitaryRecord at executed ⊢
    unfold prepared
    rw [Circuit.execute_seq, Workspace.setup_execute, Circuit.execute_identity_embed, executed,
      ExecutionState.applyUnitary_mapClassical]
    simp only [State.mapHistory, ExecutionState.executionState_mapClassical_comp, Function.comp_def]
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  · intro caller store reads
    have initialized := Workspace.setup_agrees (services := services) scratch distinct lift
      separate measured reads
    have related := matchesOriginal caller _ initialized
    exact ⟨related.1.reads, related.2 environment.quantum⟩

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase
