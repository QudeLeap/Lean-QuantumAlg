/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.GCD.ScopedRemainder
import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record

/-!
# Stored-condition execution of the Euclidean loop body

The actual active bit selects either the scoped five-operation remainder
update or identity. The complete state equation reads that bit from each
incoming store block. The loop invariant is established internally by
initialization and preserved by this selected update.
-/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.GCD

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- Record the actual Store and the selected finite path of the same stored-bit instruction. -/
def guardedRemainderStep {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (first second : CWriteRef ctx (.unsignedWord width))
    (zero : CInputRef ctx (.unsignedWord width)) (active : CWriteRef ctx .bit)
    (store : Store ctx) : Store ctx × (guardedRemainder (model := model) first second zero
      active).Path :=
  Circuit.ifBitStoreRecord (cellRead active)
    (scopedRemainder (model := model) first second zero active) (.id ctx)
    (scopedRemainderStep (model := model) first second zero active) (fun before => (before, ()))
    store

/-- The actual selection keeps the complete Store, reference, service state and incoming history. -/
lemma gcdGuardedRemainder_execute {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (first second : CWriteRef ctx (.unsignedWord width))
    (zero : CInputRef ctx (.unsignedWord width)) (active : CWriteRef ctx .bit)
    {environment : model.Environment}
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (guardedRemainder (model := model) first second zero active).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        let result := guardedRemainderStep (model := model) first second zero active entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  refine Circuit.execute_ifBitStoreRecord (cellRead active)
    (scopedRemainder (model := model) first second zero active) (.id ctx) environment
    (scopedRemainderStep (model := model) first second zero active) (fun before => (before, ()))
    ?_ ?_ Reference state
  · intro reference history _ current
    exact gcdScopedRemainder_execute (model := model) first second zero active reference current
  · intro reference history _ current
    exact (Circuit.execute_id_mapClassical (environment := environment) reference current).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)

/-- The state update follows the actual bit, including an untouched inactive arm. -/
lemma gcdGuardedRemainder_step_store {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (first second : CWriteRef ctx (.unsignedWord width))
    (zero : CInputRef ctx (.unsignedWord width)) (active : CWriteRef ctx .bit)
    (store : Store ctx) :
    (guardedRemainderStep (model := model) first second zero active store).1 =
      if (store.read (cellRead active)).toBool then
        (scopedRemainderStep (model := model) first second zero active store).1 else store :=
  Circuit.ifBitStoreRecord_store (cellRead active)
    (scopedRemainder (model := model) first second zero active) (.id ctx)
    (scopedRemainderStep (model := model) first second zero active) (fun before => (before, ()))
    store

/-- Decode the two current word cells to the established pure Euclidean state. -/
def storedEuclidState (first second : CWriteRef ctx (.unsignedWord width))
    (store : Store ctx) : ClassicalAlgorithms.NumberTheory.Euclid.State :=
  decodeEuclidState (store.read (cellRead first)) (store.read (cellRead second))

/-- Internal initialization invariant: an actual zero word and its actual nonzero branch bit. -/
def storedEuclidReady (first : CWriteRef ctx (.unsignedWord width))
    (zero : CInputRef ctx (.unsignedWord width)) (active : CWriteRef ctx .bit)
    (store : Store ctx) : Prop :=
  (store.read zero).toNat = 0 ∧
    (store.read (cellRead active)).toBool = decide ((store.read (cellRead first)).toNat ≠ 0)

/-- The selected body preserves initialization and realizes the terminating Euclidean step. -/
lemma gcdGuardedRemainder_store_transition {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (first second : CWriteRef ctx (.unsignedWord width))
    (zero : CInputRef ctx (.unsignedWord width)) (active : CWriteRef ctx .bit)
    (firstSecond : first.key ≠ second.key)
    (activeFirst : active.key ≠ first.key) (activeSecond : active.key ≠ second.key)
    (firstZero : first.key ∉ zero.storageKeys) (secondZero : second.key ∉ zero.storageKeys)
    (activeZero : active.key ∉ zero.storageKeys) (store : Store ctx)
    (ready : storedEuclidReady first zero active store) :
    let final := (guardedRemainderStep (model := model) first second zero active store).1
    storedEuclidReady first zero active final ∧
      storedEuclidState first second final =
        if (storedEuclidState first second store).first = 0 then
          storedEuclidState first second store else
          ClassicalAlgorithms.NumberTheory.Euclid.step
            (storedEuclidState first second store) := by
  dsimp only
  rw [gcdGuardedRemainder_step_store]
  by_cases selected : (store.read (cellRead active)).toBool = true
  · rw [ite_eq_left selected]
    have nonzero : (store.read (cellRead first)).toNat ≠ 0 :=
      of_decide_eq_true (ready.2.symm.trans selected)
    have nonzeroState : (storedEuclidState first second store).first ≠ 0 := nonzero
    rw [ite_eq_right nonzeroState]
    have actual := gcdScopedRemainder_store_values first second zero active
      firstSecond activeFirst activeSecond firstZero secondZero activeZero store
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (congrArg CShape.Value.toNat actual.2.2.2).trans ready.1
    · rw [actual.2.2.1, actual.1, ready.1]
    · unfold storedEuclidState decodeEuclidState
        ClassicalAlgorithms.NumberTheory.Euclid.step
      rw [actual.1, actual.2.1]
  · rw [ite_eq_right selected]
    have finished : (store.read (cellRead first)).toNat = 0 := by
      by_contra nonzero
      apply selected
      rw [ready.2]
      exact decide_eq_true nonzero
    have finishedState : (storedEuclidState first second store).first = 0 := finished
    rw [ite_eq_left finishedState]
    exact ⟨ready, rfl⟩

end

end QuantumAlg.ClassicalRoutines.NumberTheory.GCD
