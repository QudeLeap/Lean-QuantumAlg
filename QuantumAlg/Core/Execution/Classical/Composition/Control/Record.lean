/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Classical.Composition.Record
import all QuantumAlg.Core.Execution.Classical.Composition.Record
import all QuantumAlg.Core.Execution.Classical.Composition.Control

/-!
# Exact store records for two fixed Boolean arms

The actual stored bit selects one complete child path. Its other arm remains
part of the static circuit. The execution equation preserves every persistent
service state, old history, external reference, and subnormalized block.
-/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}

/-- Read the actual bit and retain the complete path of its fixed selected arm. -/
@[expose] public def ifBitStoreRecord (input : CInputRef ctx .bit)
    (whenTrue whenFalse : Circuit model ctx ctx allowAllocation)
    (firstStep : Store ctx → Store ctx × whenTrue.Path)
    (secondStep : Store ctx → Store ctx × whenFalse.Path) (store : Store ctx) :
    Store ctx × (Circuit.ifBit input whenTrue whenFalse).Path :=
  if (store.read input).toBool then
    let result := firstStep store
    (result.1, Sum.inl result.2)
  else
    let result := secondStep store
    (result.1, Sum.inr result.2)

/-- The selected complete child supplies the actual final caller store. -/
public lemma ifBitStoreRecord_store (input : CInputRef ctx .bit)
    (whenTrue whenFalse : Circuit model ctx ctx allowAllocation)
    (firstStep : Store ctx → Store ctx × whenTrue.Path)
    (secondStep : Store ctx → Store ctx × whenFalse.Path) (store : Store ctx) :
    (ifBitStoreRecord input whenTrue whenFalse firstStep secondStep store).1 =
      if (store.read input).toBool then (firstStep store).1 else (secondStep store).1 := by
  unfold ifBitStoreRecord
  split <;> rfl

open scoped Classical in
/-- Store-only fixed-arm equations retain the full reference, service state, and prior history. -/
public lemma execute_ifBitStoreRecord (input : CInputRef ctx .bit)
    (whenTrue whenFalse : Circuit model ctx ctx allowAllocation)
    (environment : model.Environment)
    (firstStep : Store ctx → Store ctx × whenTrue.Path)
    (secondStep : Store ctx → Store ctx × whenFalse.Path)
    (firstEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
      whenTrue.execute environment Reference state =
        state.mapClassical (fun entry =>
          let result := firstStep entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2)))))
    (secondEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
      whenFalse.execute environment Reference state =
        state.mapClassical (fun entry =>
          let result := secondStep entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2)))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (Circuit.ifBit input whenTrue whenFalse).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := ifBitStoreRecord input whenTrue whenFalse firstStep secondStep entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  refine (execute_ifBit_mapClassical environment input whenTrue whenFalse
    (preserveHiddenRecord (model := model) firstStep)
    (preserveHiddenRecord (model := model) secondStep) ?_ ?_ Reference state).trans ?_
  · intro reference history _ current
    exact (firstEquation reference current).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  · intro reference history _ current
    exact (secondEquation reference current).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  · apply ExecutionState.executionState_mapClassical_congr
    funext entry
    cases choice : (entry.1.read input).toBool <;>
      simp only [conditionalClassicalStep, ifBitStoreRecord, preserveHiddenRecord,
        choice, Bool.false_eq_true, ↓reduceIte]

end

end QuantumAlg.Circuit
