/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed.Initialization
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Execution

/-! # The actual two-scope power execution and its original-store frame -/

namespace QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime.Borrowed

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width exponentWidth : Nat}

/-- The concrete body update and its complete four-stage path. -/
def powerBodyStep (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store (powerCtx ctx width)) :
    Store (powerCtx ctx width) × (powerBody (model := model) modulus base exponent output).Path :=
  let unpacked := BitWord.instructionStep (execution := model) (unpackBaseOp base) store
  let initialized :=
    BitWord.instructionStep (execution := model) (initializeOp ctx width) unpacked.1
  let powered := foldStep (model := model)
    (wordRead (baseCell ctx width)) (underPower modulus width)
    (accumulatorCell ctx width)
    (List.ofFn (fun index : Fin exponentWidth =>
      CInputRef.wordBitGet (underPower exponent width) index)) initialized.1
  let copied := BitWord.instructionStep (execution := model) (copyResultOp output) powered.1
  (copied.1, (unpacked.2, (initialized.2, (powered.2, copied.2))))

/-- The one actual interpreter executes precisely the body record on each full reference block. -/
lemma nativePower_body_execute (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) {environment : model.Environment}
    (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (powerCtx ctx width) Reference (model.HiddenState × History)) :
    (powerBody (model := model) modulus base exponent output).execute environment Reference state =
      state.mapClassical (fun entry =>
        ((powerBodyStep (model := model) modulus base exponent output entry.1).1,
          (entry.2.1,
            (entry.2.2,
              (powerBodyStep (model := model) modulus base exponent output entry.1).2)))) := by
  simp only [powerBody, exponentCircuit, Circuit.execute_seq,
    BitWord.bitWord_instruction_execute,
    nativePower_fold_execute, State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  congr 1
  exact Subsingleton.elim _ _

/-- The actual outer store and complete body path after matching lexical releases. -/
def intoStep (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) :
    Store ctx × (into (model := model) modulus base exponent output).Path :=
  let body := powerBodyStep (model := model) modulus base exponent output (enterPower store width)
  (leavePower body.1, body.2)

/-- The actual borrowed-modulus program preserves the reference and returns the full path. -/
lemma nativePower_into_execute (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) {environment : model.Environment}
    (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (into (model := model) modulus base exponent output).execute environment Reference state =
      state.mapClassical (fun entry =>
        ((intoStep (model := model) modulus base exponent output entry.1).1,
          (entry.2.1, (entry.2.2,
            (intoStep (model := model) modulus base exponent output entry.1).2)))) := by
  let inner := powerBody (model := model) modulus base exponent output
  let innerUpdate := powerBodyStep (model := model) modulus base exponent output
  let baseScope := Circuit.workspace (baseCtx ctx width) (baseCtx ctx width).canonicalFreshKey
    (.unsignedWord width) (baseCtx ctx width).canonicalFreshKey_fresh inner
  let baseUpdate : Store (baseCtx ctx width) → Store (baseCtx ctx width) × baseScope.Path :=
    fun store =>
      let next := innerUpdate (store.pushWorkspace (baseCtx ctx width).canonicalFreshKey
        (.unsignedWord width) (baseCtx ctx width).canonicalFreshKey_fresh)
      (Store.popWorkspace (baseCtx ctx width).canonicalFreshKey (.unsignedWord width)
        (baseCtx ctx width).canonicalFreshKey_fresh next.1, next.2)
  refine (Circuit.execute_workspace_mapClassical (environment := environment) ctx.canonicalFreshKey
    (.unsignedWord width) ctx.canonicalFreshKey_fresh baseScope
    (fun entry => let next := baseUpdate entry.1; ((next.1, entry.2), next.2))
    (fun reference {_} _ initial => ?_) Reference state).trans ?_
  · refine (Circuit.execute_workspace_mapClassical (environment := environment)
      (baseCtx ctx width).canonicalFreshKey (.unsignedWord width)
      (baseCtx ctx width).canonicalFreshKey_fresh inner
      (fun entry => let next := innerUpdate entry.1; ((next.1, entry.2), next.2))
      (fun reference' {_} _ initial' => nativePower_body_execute modulus base exponent output
        reference' initial') reference initial).trans ?_
    congr 1
  · congr 1

private lemma body_borrowed (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store (powerCtx ctx width)) :
    (powerBodyStep (model := model) modulus base exponent output store).1.readBorrowedClassical =
      store.readBorrowedClassical := by
  simp only [powerBodyStep, BitWord.instructionStep, Store.readBorrowedClassical_applyOp,
    nativePower_fold_borrowed_values]

/-- Actual allocation and release preserve the complete outer borrowed classical value. -/
lemma nativePower_into_borrowed_values (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) :
    (intoStep (model := model) modulus base exponent output store).1.readBorrowedClassical =
      store.readBorrowedClassical := by
  simp only [intoStep, leavePower, Store.readBorrowedClassical_popWorkspace, body_borrowed,
    enterPower, Store.readBorrowedClassical_pushWorkspace]

/-- Only the declared outer destination can change among the original structural reads. -/
lemma nativePower_into_read_other (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx)
    {shape : CShape} (other : CInputRef ctx shape)
    (separate : output.key ∉ other.storageKeys) :
    ((intoStep (model := model) modulus base exponent output store).1).read other =
      store.read other := by
  have oldFree : (writeUnderPower output width).key ∉ (underPower other width).storageKeys := by
    change output.key ∉ (underPower other width).storageKeys
    simpa only [underPower, CInputRef.storageKeys_underWorkspace] using separate
  have accumulatorFree := (input_separation other width).2
  unfold intoStep
  rw [leavePower_read]
  unfold powerBodyStep
  simp only [BitWord.instructionStep]
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (copyResultOp output)
    (underPower other width) oldFree]
  rw [nativePower_fold_read_other (model := model) _ _ _ _ (underPower other width) accumulatorFree]
  exact initialized_read_original base store other

/-- The same actual execution jointly restores all borrowed storage and every external reference. -/
lemma nativePower_into_borrowedRestored (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) {environment : model.Environment}
    (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (into (model := model) modulus base exponent output).BorrowedRestored Reference state
      ((into (model := model) modulus base exponent output).execute
        environment Reference state) := by
  rw [Circuit.BorrowedRestored, observeBorrowedAfter_sameContext, nativePower_into_execute]
  refine Eq.trans ?_ (observeBorrowed_mapClassical (ctx := ctx) (Reference := Reference)
    (H := model.HiddenState × History)
    (K := model.HiddenState ×
      (History × (into (model := model) modulus base exponent output).Path)) state
    (fun entry => ((intoStep (model := model) modulus base exponent output entry.1).1,
      (entry.2.1, (entry.2.2, (intoStep (model := model) modulus base exponent output entry.1).2))))
    (fun entry => nativePower_into_borrowed_values (model := model) modulus base exponent output
      entry.1))
  congr 1
  congr 1
  exact Subsingleton.elim _ _

end

end QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime.Borrowed
