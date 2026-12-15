/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Constants.Scope
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Constants
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-!
# Actual constant-scope cleanup after the proved preparation prefix

The existing right-associated body records preparation, the consumer, and both
native cleanup outputs in its original order. This equation exposes the actual
preparation-consumer prefix without inserting another preparation or changing
its path type. Both real workspace pops occur after the same paid cleanup.
The second law transports the original supported input through the two actual
workspace entries; it supplies no prepared value or child correctness premise.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Constants.Scope

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution

variable {model : ExecutionModel} [BitWord.Selected model] {caller : RuntimeCtx model.kind}
  {capacity : Nat}

/-- The actual cleanup restores the original right-associated preparation and consumer paths. -/
lemma body_execute_prepared (input : CInputRef caller (.unsignedWord capacity))
    (program : Circuit model (context caller capacity) (context caller capacity))
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (context caller capacity) Reference (model.HiddenState × History)) :
    (body input program).execute environment Reference state =
      (((Constants.prepare (model := model) (refs input)).seq program).execute
        environment Reference state).mapClassical (fun entry =>
          let actual := Constants.cleanupStep (model := model) (refs input) entry.1 true
          (actual.1, (entry.2.1, (entry.2.2.1,
            (entry.2.2.2.1, (entry.2.2.2.2, actual.2)))))) := by
  simp only [body, Circuit.execute_seq, Constants.cleanup_execute, State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The two genuine exits follow the same prefix, both real clears, and every actual record. -/
lemma code_execute_prepared (input : CInputRef caller (.unsignedWord capacity))
    (program : Circuit model (context caller capacity) (context caller capacity))
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State caller Reference (model.HiddenState × History)) :
    (code input program).execute environment Reference state =
      State.popWorkspace (plusKey caller) (.unsignedWord (capacity + 3))
        caller.canonicalFreshKey_fresh
        (State.popWorkspace (halfKey caller capacity) (.unsignedWord (capacity + 3))
          (plusCtx caller capacity).canonicalFreshKey_fresh
          ((((Constants.prepare (model := model) (refs input)).seq program).execute
            environment Reference
            ((state.pushWorkspace (plusKey caller) (.unsignedWord (capacity + 3))
              caller.canonicalFreshKey_fresh).pushWorkspace (halfKey caller capacity)
                (.unsignedWord (capacity + 3)) (plusCtx caller capacity).canonicalFreshKey_fresh)
            ).mapClassical (fun entry =>
              let actual := Constants.cleanupStep (model := model) (refs input) entry.1 true
              (actual.1, (entry.2.1, (entry.2.2.1,
                (entry.2.2.2.1, (entry.2.2.2.2, actual.2)))))))) := by
  rw [code_execute, body_execute_prepared]
  apply congrArg (State.popWorkspace (plusKey caller) (.unsignedWord (capacity + 3))
    caller.canonicalFreshKey_fresh)
  apply congrArg (State.popWorkspace (halfKey caller capacity) (.unsignedWord (capacity + 3))
    (plusCtx caller capacity).canonicalFreshKey_fresh)
  exact ExecutionState.executionState_mapClassical_congr _ rfl

omit [BitWord.Selected model] in
/-- Actual constant-cell entry preserves the original supported input at every positive block. -/
lemma pushed_source_supported (input : CInputRef caller (.unsignedWord capacity))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference History) (value : Nat)
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read input).toNat = value) :
    let entered := (state.pushWorkspace (plusKey caller) (.unsignedWord (capacity + 3))
      caller.canonicalFreshKey_fresh).pushWorkspace (halfKey caller capacity)
        (.unsignedWord (capacity + 3)) (plusCtx caller capacity).canonicalFreshKey_fresh
    ∀ result, 0 < (entered.block result).mass →
      (result.1.read (refs input).input).toNat = value := by
  dsimp only
  intro result positive
  let first := state.pushWorkspace (plusKey caller) (.unsignedWord (capacity + 3))
    caller.canonicalFreshKey_fresh
  have secondEquation :
      (first.pushWorkspace (halfKey caller capacity) (.unsignedWord (capacity + 3))
        (plusCtx caller capacity).canonicalFreshKey_fresh) =
        first.mapClassical (fun entry =>
          (entry.1.pushWorkspace (halfKey caller capacity) (.unsignedWord (capacity + 3))
            (plusCtx caller capacity).canonicalFreshKey_fresh, entry.2)) :=
    (State.state_pushWorkspace_as_mapClassical (halfKey caller capacity)
      (.unsignedWord (capacity + 3)) (plusCtx caller capacity).canonicalFreshKey_fresh
        Reference first).trans (ExecutionState.executionState_mapClassical_congr _ rfl)
  rw [secondEquation] at positive
  obtain ⟨middle, secondStored, middlePositive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff first
      (fun entry => (entry.1.pushWorkspace (halfKey caller capacity)
        (.unsignedWord (capacity + 3)) (plusCtx caller capacity).canonicalFreshKey_fresh,
          entry.2)) result).mp positive
  have firstEquation : first = state.mapClassical (fun entry =>
      (entry.1.pushWorkspace (plusKey caller) (.unsignedWord (capacity + 3))
        caller.canonicalFreshKey_fresh, entry.2)) :=
    (State.state_pushWorkspace_as_mapClassical (plusKey caller) (.unsignedWord (capacity + 3))
      caller.canonicalFreshKey_fresh Reference state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  rw [firstEquation] at middlePositive
  obtain ⟨before, firstStored, beforePositive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state
      (fun entry => (entry.1.pushWorkspace (plusKey caller) (.unsignedWord (capacity + 3))
        caller.canonicalFreshKey_fresh, entry.2)) middle).mp middlePositive
  have stored : pushed (capacity := capacity) before.1 = result.1 :=
    (congrArg (fun store : Store (plusCtx caller capacity) =>
      store.pushWorkspace (halfKey caller capacity) (.unsignedWord (capacity + 3))
        (plusCtx caller capacity).canonicalFreshKey_fresh) (congrArg Prod.fst firstStored)).trans
      (congrArg Prod.fst secondStored)
  exact (congrArg (fun store : Store (context caller capacity) =>
    (store.read (refs input).input).toNat) stored.symm).trans
      ((congrArg CShape.Value.toNat (source_read input before.1)).trans
        (fixed before beforePositive))

end

end Inversion.Runtime.Constants.Scope

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
