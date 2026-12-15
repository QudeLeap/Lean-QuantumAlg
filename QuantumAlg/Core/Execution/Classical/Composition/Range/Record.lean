/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Classical.Composition.Record
import all QuantumAlg.Core.Execution.Classical.Composition.Record

/-!
# Records and execution of actual indexed finite sequences

Finite circuit sequences compose records in increasing index order.
Their interpreter equations retain the caller store, persistent
service state, prior history and each component path.
-/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
variable {allowAllocation : Bool}

/-- Compose the supplied actual circuits in increasing finite-index order. -/
@[expose] public def forRange :
    (count : Nat) → (Fin count → Circuit model ctx ctx allowAllocation) →
      Circuit model ctx ctx allowAllocation
  | 0, _body => .id (model := model) ctx
  | count + 1, body => .seq (body 0) (forRange count (fun index => body index.succ))

/-- Record each component on the actual store and service state returned by its predecessor. -/
@[expose] public def forRangeRecord : (count : Nat) →
    (body : Fin count → Circuit model ctx ctx allowAllocation) →
    (records : ∀ index, Store ctx × model.HiddenState →
      (Store ctx × model.HiddenState) × (body index).Path) →
      Store ctx × model.HiddenState →
        (Store ctx × model.HiddenState) × (forRange count body).Path
  | 0, _body, _records, entry => (entry, ())
  | count + 1, body, records, entry =>
      sequenceRecord (body 0) (forRange count (fun index => body index.succ))
        (records 0) (forRangeRecord count (fun index => body index.succ)
          (fun index => records index.succ)) entry

/-- The chronological fold retains both the actual caller store and persistent service state. -/
public lemma forRangeRecord_state (count : Nat)
    (body : Fin count → Circuit model ctx ctx allowAllocation)
    (records : ∀ index, Store ctx × model.HiddenState →
      (Store ctx × model.HiddenState) × (body index).Path)
    (entry : Store ctx × model.HiddenState) :
    (forRangeRecord count body records entry).1 =
      (List.ofFn (fun index => fun current => (records index current).1)).foldl
        (fun current update => update current) entry := by
  induction count generalizing entry with
  | zero => rfl
  | succ count ih =>
      change (forRangeRecord count (fun index => body index.succ)
        (fun index => records index.succ) (records 0 entry).1).1 = _
      rw [ih, List.ofFn_succ, List.foldl_cons]

/-- Caller storage is the store projection of that same chronological state fold. -/
public lemma forRangeRecord_store (count : Nat)
    (body : Fin count → Circuit model ctx ctx allowAllocation)
    (records : ∀ index, Store ctx × model.HiddenState →
      (Store ctx × model.HiddenState) × (body index).Path)
    (entry : Store ctx × model.HiddenState) :
    (forRangeRecord count body records entry).1.1 =
      ((List.ofFn (fun index => fun current => (records index current).1)).foldl
        (fun current update => update current) entry).1 :=
  congrArg Prod.fst (forRangeRecord_state count body records entry)

/-- Record a range of caller-store updates that retain the selected model's service state. -/
@[expose] public def forRangeStoreRecord (count : Nat)
    (body : Fin count → Circuit model ctx ctx allowAllocation)
    (records : ∀ index, Store ctx → Store ctx × (body index).Path) :
    Store ctx → Store ctx × (forRange count body).Path :=
  match count with
  | 0 => fun store => (store, ())
  | count + 1 => fun store =>
      sequenceStoreRecord (body 0) (forRange count (fun index => body index.succ))
        (records 0) (forRangeStoreRecord count (fun index => body index.succ)
          (fun index => records index.succ)) store

/-- Store-only range records have the same chronological caller-store fold. -/
public lemma forRangeStoreRecord_store (count : Nat)
    (body : Fin count → Circuit model ctx ctx allowAllocation)
    (records : ∀ index, Store ctx → Store ctx × (body index).Path) (store : Store ctx) :
    (forRangeStoreRecord count body records store).1 =
      (List.ofFn (fun index => fun current => (records index current).1)).foldl
        (fun current update => update current) store := by
  induction count generalizing store with
  | zero => rfl
  | succ count ih =>
      change (forRangeStoreRecord count (fun index => body index.succ)
        (fun index => records index.succ) (records 0 store).1).1 = _
      rw [ih, List.ofFn_succ, List.foldl_cons]

open scoped Classical in
/-- Component equations determine the complete record and current service state at each slot. -/
public lemma execute_forRangeRecord (count : Nat)
    (body : Fin count → Circuit model ctx ctx allowAllocation)
    (environment : model.Environment)
    (records : ∀ index, Store ctx × model.HiddenState →
      (Store ctx × model.HiddenState) × (body index).Path)
    (equations : ∀ index (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
      (body index).execute environment Reference state = state.mapClassical (fun entry =>
        let result := records index (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (forRange count body).execute environment Reference state = state.mapClassical (fun entry =>
      let result := forRangeRecord count body records (entry.1, entry.2.1)
      (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  induction count generalizing Reference History with
  | zero =>
      exact (execute_id_mapClassical (allowAllocation := allowAllocation)
        (model := model) (environment := environment) Reference state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  | succ count ih =>
      exact execute_sequenceRecord (body 0)
        (forRange count (fun index => body index.succ)) environment (records 0)
        (forRangeRecord count (fun index => body index.succ) (fun index => records index.succ))
        (equations 0) (fun reference {_} _ current =>
          ih _ _ (fun index => equations index.succ) reference current) Reference state

open scoped Classical in
/-- Store-only component equations determine a range while preserving service state. -/
public lemma execute_forRangeStoreRecord (count : Nat)
    (body : Fin count → Circuit model ctx ctx allowAllocation)
    (environment : model.Environment)
    (records : ∀ index, Store ctx → Store ctx × (body index).Path)
    (equations : ∀ index (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
      (body index).execute environment Reference state = state.mapClassical (fun entry =>
        let result := records index entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (forRange count body).execute environment Reference state = state.mapClassical (fun entry =>
      let result := forRangeStoreRecord count body records entry.1
      (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  induction count generalizing Reference History with
  | zero =>
      exact (execute_id_mapClassical (allowAllocation := allowAllocation)
        (model := model) (environment := environment) Reference state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  | succ count ih =>
      exact execute_sequenceStoreRecord (body 0)
        (forRange count (fun index => body index.succ)) environment (records 0)
        (forRangeStoreRecord count (fun index => body index.succ)
          (fun index => records index.succ))
        (equations 0) (fun reference {_} _ current =>
          ih (fun index => body index.succ) (fun index => records index.succ)
            (fun index => equations index.succ) reference current) Reference state

end

end QuantumAlg.Circuit
