/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.ActiveStep.Scoped
import all QuantumAlg.Core.Execution.Classical.Composition
import all QuantumAlg.Core.Execution.Classical.Composition.Control

/-!
# The actual stored-condition extended-Euclidean update

The incoming activity bit selects the existing scoped body or identity.
The same selected record retains the real store, sum path and every full
quantum-reference block. Signed ranges are needed only for an active step.
-/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.XGCD.Native

open Execution ClassicalWorkspace

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- Initialization establishes a real zero word and an activity bit matching the first remainder. -/
def storedReady (cells : Cells ctx (stateShapes width))
    (zero : CInputRef ctx (.unsignedWord width)) (store : Store ctx) : Prop :=
  (store.read zero).toNat = 0 ∧
    (store.read (GCD.cellRead (activeCell cells))).toBool =
      decide ((storedState cells store).first ≠ 0)

/-- The selected record reads the actual incoming activity cell and retains its actual sum path. -/
def guardedActiveRecord {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (cells : Cells ctx (stateShapes width))
    (zero : CInputRef ctx (.unsignedWord width))
    (record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) × (scopedActive
      (model := model) cells zero).Path)
    (store : Store ctx × model.HiddenState) : (Store ctx × model.HiddenState) × (guardedActive
      (model := model) cells zero).Path :=
  match store.1.read (GCD.cellRead (activeCell cells)) with
  | .bit true =>
      let selected := record store
      (selected.1, Sum.inl selected.2)
  | .bit false => (store, Sum.inr ())

/-- The actual branch has the same complete store and path record as its selected execution. -/
lemma xgcdNativeGuardedActive_execute {model : ExecutionModel}
    {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (cells : Cells ctx (stateShapes width))
    (zero : CInputRef ctx (.unsignedWord width))
    (record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) × (scopedActive
      (model := model) cells zero).Path)
    (equation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
      (scopedActive (model := model) cells zero).execute
        environment Reference state = state.mapClassical
        (fun entry =>
        let result := record (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (guardedActive (model := model) cells zero).execute
      environment Reference state = state.mapClassical (fun
      entry =>
      let result := guardedActiveRecord (model := model) cells zero record (entry.1, entry.2.1)
      (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  refine (Circuit.execute_ifBit_mapClassical (environment := environment)
    (GCD.cellRead (activeCell cells)) (scopedActive (model := model) cells zero)
    (Circuit.id (model := model) ctx) record (fun before => (before, ()))
    equation ?_ Reference state).trans ?_
  · intro reference history _ initial
    exact (Circuit.execute_id_mapClassical (environment := environment)
      reference initial).trans (ExecutionState.executionState_mapClassical_congr _ rfl)
  · apply ExecutionState.executionState_mapClassical_congr
    funext entry
    cases chosen : entry.1.read (GCD.cellRead (activeCell cells)) with
    | bit choice =>
      cases choice <;>
        simp only [guardedActiveRecord, chosen, CShape.Value.toBool,
          Circuit.conditionalClassicalStep] <;> rfl

/-- The recorded sum arm retains the actual incoming activity value. -/
lemma xgcdNativeGuardedActive_record_active {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (cells : Cells ctx (stateShapes width))
    (zero : CInputRef ctx (.unsignedWord width))
    (record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (scopedActive (model := model) cells zero).Path)
    (store : Store ctx × model.HiddenState) :
    guardedBranchActive (guardedActiveRecord (model := model) cells zero record store).2 =
      (store.1.read (GCD.cellRead (activeCell cells))).toBool := by
  cases chosen : store.1.read (GCD.cellRead (activeCell cells)) with
  | bit choice =>
    cases choice <;>
      simp only [guardedActiveRecord, chosen, guardedBranchActive, CShape.Value.toBool]

/-- The returned store follows the real bit; the inactive arm retains the entire input store. -/
lemma xgcdNativeGuardedActive_record_store {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (cells : Cells ctx (stateShapes width))
    (zero : CInputRef ctx (.unsignedWord width))
    (record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) × (scopedActive
      (model := model) cells zero).Path)
    (store : Store ctx × model.HiddenState) :
    (guardedActiveRecord (model := model) cells zero record store).1 =
      if (store.1.read (GCD.cellRead (activeCell cells))).toBool then
        (record store).1 else store := by
  dsimp only [guardedActiveRecord]
  cases value : store.1.read (GCD.cellRead (activeCell cells)) with
  | bit bit => cases bit <;> rfl

/-- The actual selected record preserves readiness and realizes the original stopping rule. -/
lemma xgcdNativeGuardedActive_actualRecord {model : ExecutionModel}
    {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (cells : Cells ctx (stateShapes width)) (distinct : cells.Distinct)
    (zero : CInputRef ctx (.unsignedWord width))
    (stateZero : ∀ index : Fin 7, stateKey cells index ∉ zero.storageKeys) :
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) × (guardedActive
      (model := model) cells zero).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (guardedActive (model := model) cells zero).execute environment Reference state =
          state.mapClassical (fun entry =>
            let result := record (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        (∀ {shape : CShape} (other : CInputRef ctx shape),
          (∀ index : Fin 7, stateKey cells index ∉ other.storageKeys) →
            ((record before).1.1).read other = before.1.read other) ∧
        (storedReady cells zero before.1 →
          ((storedState cells before.1).first ≠ 0 →
            ClassicalAlgorithms.NumberTheory.XGCD.signedRepresentable
              (PureXGCD.executionCoefficientWidth width)
              (PureXGCD.step (storedState cells before.1)).firstLeftCoefficient ∧
            ClassicalAlgorithms.NumberTheory.XGCD.signedRepresentable
              (PureXGCD.executionCoefficientWidth width)
              (PureXGCD.step (storedState cells before.1)).firstRightCoefficient) →
          storedReady cells zero (record before).1.1 ∧
            storedState cells (record before).1.1 =
              if (storedState cells before.1).first = 0 then storedState cells before.1
              else PureXGCD.step (storedState cells before.1)) := by
  obtain ⟨scopedRecord, equation, correct⟩ :=
    xgcdNativeScopedActive_actualRecord (model := model) (width := width) cells distinct zero
      stateZero
  refine ⟨guardedActiveRecord (model := model) cells zero scopedRecord,
    xgcdNativeGuardedActive_execute cells zero scopedRecord equation, ?_⟩
  intro before
  constructor
  · intro shape other free
    rw [xgcdNativeGuardedActive_record_store]
    split
    · exact (correct before).1 other free
    · rfl
  · intro ready ranges
    rw [xgcdNativeGuardedActive_record_store]
    by_cases selected : (before.1.read (GCD.cellRead (activeCell cells))).toBool = true
    · rw [ite_eq_left selected]
      have nonzero : (storedState cells before.1).first ≠ 0 :=
        of_decide_eq_true (ready.2.symm.trans selected)
      rw [ite_eq_right nonzero]
      refine ⟨⟨?_, (correct before).2.2 ready.1⟩,
        (correct before).2.1 (ranges nonzero).1 (ranges nonzero).2⟩
      exact (congrArg CShape.Value.toNat ((correct before).1 zero stateZero)).trans ready.1
    · rw [ite_eq_right selected]
      have finished : (storedState cells before.1).first = 0 := by
        by_contra nonzero
        exact selected (ready.2.trans (decide_eq_true nonzero))
      rw [ite_eq_left finished]
      exact ⟨ready, rfl⟩

end

end QuantumAlg.ClassicalRoutines.NumberTheory.XGCD.Native
