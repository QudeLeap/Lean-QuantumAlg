/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Retained.Context
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Execution.Interpret.Laws

/-! # Execution and structural reads for the two literal retained output cells -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native

open Execution ClassicalAlgorithms.EllipticCurve

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {kind : ProblemKind} {ctx : RuntimeCtx kind}

/-- The real retained entry initializes acceptance first and the scalar point second. -/
def retainedInitialStore (width : Nat) (before : Store ctx) : Store (retainedCtx ctx width) :=
  (before.pushRetained ctx.canonicalFreshKey .bit ctx.canonicalFreshKey_fresh).pushRetained
    (acceptedCtx ctx).canonicalFreshKey (PointShape width)
    (acceptedCtx ctx).canonicalFreshKey_fresh

/-- Both actual allocations preserve each original structural input value. -/
lemma retainedInitialStore_read (width : Nat) (before : Store ctx)
    {shape : CShape} (input : CInputRef ctx shape) :
    (retainedInitialStore width before).read (retainedInput width input) = before.read input :=
  (Store.read_pushRetained_underRetained
    (before.pushRetained ctx.canonicalFreshKey .bit ctx.canonicalFreshKey_fresh)
    (acceptedCtx ctx).canonicalFreshKey (PointShape width)
    (acceptedCtx ctx).canonicalFreshKey_fresh
    (input.underRetained ctx.canonicalFreshKey .bit ctx.canonicalFreshKey_fresh)).trans
    (Store.read_pushRetained_underRetained before ctx.canonicalFreshKey .bit
      ctx.canonicalFreshKey_fresh input)

/-- Both actual retained allocations preserve every full quantum-reference block. -/
lemma retainOutputs_execute {model : ExecutionModel} {environment : model.Environment}
    (ctx : RuntimeCtx model.kind) (width : Nat)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (retainOutputs ctx width).execute environment Reference state = state.mapClassical (fun entry =>
      (retainedInitialStore width entry.1, (entry.2.1, (entry.2.2, ((), ()))))) := by
  dsimp only [retainOutputs, retainedInitialStore, retainedCtx, acceptedCtx]
  rw [Circuit.execute_seq]
  erw [Circuit.execute_retain, Circuit.execute_retain]
  simp only [State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  congr 1
  exact Subsingleton.elim _ _

private lemma three_maps_eq {A B C D : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] {R : Register}
    (firstDecision : DecidableEq B) (secondDecision : DecidableEq C)
    (thirdDecision finalDecision : DecidableEq D) (state : ExecutionState A R)
    (first : A → B) (second : B → C) (third : C → D) :
    @ExecutionState.mapClassical C D _ _ R thirdDecision
      (@ExecutionState.mapClassical B C _ _ R secondDecision
        (@ExecutionState.mapClassical A B _ _ R firstDecision state first) second) third =
      @ExecutionState.mapClassical A D _ _ R finalDecision state (third ∘ second ∘ first) := by
  let : DecidableEq B := firstDecision
  let : DecidableEq C := secondDecision
  let : DecidableEq D := thirdDecision
  rw [ExecutionState.executionState_mapClassical_comp,
    ExecutionState.executionState_mapClassical_comp]
  exact (Circuit.mapClassical_canonicalDecision thirdDecision state _).trans
    (Circuit.mapClassical_canonicalDecision finalDecision state _).symm

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native
