/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Fold
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Pair.Reusable.Runtime

/-! # The original indexed pair fold with the actual shared caller modulus -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticePairRecoveryFold

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel}
  {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {N sourceWidth additionalMembers : Nat}

/-- Every original pair executes in the same canonical order. -/
def runtimeInto (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N additionalMembers) : Circuit model ctx ctx :=
  Circuit.forRange (PairCount additionalMembers) fun index =>
    LatticePairReusableRecovery.runtimeInto modulus (refs.pair index)

/-- The full actual indexed record retains all pair outcomes in chronological order. -/
def runtimeStep (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N additionalMembers) (before : Store ctx) :
    Store ctx × (runtimeInto (model := model) modulus refs).Path :=
  Circuit.forRangeStoreRecord (PairCount additionalMembers)
    (fun index => LatticePairReusableRecovery.runtimeInto modulus (refs.pair index))
    (fun index => LatticePairReusableRecovery.runtimeStep modulus (refs.pair index)) before

lemma runtimeInto_execute (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N additionalMembers) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (runtimeInto modulus refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := runtimeStep (model := model) modulus refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  Circuit.execute_forRangeStoreRecord (environment := environment) _ _ _
    (fun index => LatticePairReusableRecovery.runtimeInto_execute modulus (refs.pair index))
    Reference state

private lemma runtimeStep_store (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N additionalMembers) (before : Store ctx) :
    (runtimeStep (model := model) modulus refs before).1 =
      (List.ofFn (fun index => fun current =>
        (LatticePairReusableRecovery.runtimeStep (model := model)
          modulus (refs.pair index) current).1)).foldl
        (fun current update => update current) before :=
  Circuit.forRangeStoreRecord_store _ _ _ before

lemma runtimeInto_callerFrame (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N additionalMembers) (before : Store ctx) {shape : CShape}
    (other : CInputRef ctx shape) (free : CallerFrameAvoids refs other) :
    (runtimeStep (model := model) modulus refs before).1.read other = before.read other :=
  forRange_frame (PairCount additionalMembers) _ _ other
    (fun index current => LatticePairReusableRecovery.runtimeInto_callerFrame modulus
      (refs.pair index) current other (free index)) before

private lemma foldUpdates_eq_foldIndices {StoreType : Type} {count : Nat}
    (update : Fin count → StoreType → StoreType) (before : StoreType) :
    (List.ofFn update).foldl (fun current next => next current) before =
      (List.ofFn fun index : Fin count => index).foldl
        (fun current index => update index current) before := by
  have mapped : (List.ofFn fun index : Fin count => index).map update = List.ofFn update := by
    simp only [List.map_ofFn, Function.comp_def]
  rw [← mapped, List.foldl_map]

private lemma foldUpdates_agree {StoreType : Type} {count : Nat}
    (actual expected : Fin count → StoreType → StoreType)
    (holds : StoreType → Prop)
    (agrees : ∀ index store, holds store → actual index store = expected index store)
    (retains : ∀ index store, holds store → holds (expected index store))
    (before : StoreType) (initial : holds before) :
    (List.ofFn actual).foldl (fun current next => next current) before =
      (List.ofFn expected).foldl (fun current next => next current) before := by
  rw [foldUpdates_eq_foldIndices, foldUpdates_eq_foldIndices]
  suffices ∀ (indices : List (Fin count)) (store : StoreType), holds store →
      indices.foldl (fun current index => actual index current) store =
        indices.foldl (fun current index => expected index current) store from
    this _ before initial
  intro indices
  induction indices with
  | nil => exact fun _ _ => rfl
  | cons index rest previous =>
      intro store read
      simp only [List.foldl_cons, agrees index store read]
      exact previous _ (retains index store read)

lemma runtimeStep_store_agrees (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N additionalMembers) (separation : Separation refs)
    (before : Store ctx) (free : CallerFrameAvoids refs modulus)
    (stored : (before.read modulus).toNat = N) :
    (runtimeStep (model := model) modulus refs before).1 = (step input refs before).1 := by
  rw [runtimeStep_store, step_store]
  apply foldUpdates_agree (holds := fun store : Store ctx => (store.read modulus).toNat = N)
  · intro index store read
    exact LatticePairReusableRecovery.runtimeStep_store_agrees (model := model)
      input modulus (refs.pair index) (separation.each index) store (free index) read
  · intro index store read
    have kept := LatticePairReusableRecovery.into_callerFrame (model := model) input
      (refs.pair index) store modulus (free index)
    exact (congrArg CShape.Value.toNat kept).trans read
  · exact stored

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticePairRecoveryFold
