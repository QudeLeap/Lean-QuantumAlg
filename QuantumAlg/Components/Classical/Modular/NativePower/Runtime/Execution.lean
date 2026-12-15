/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Initialization
import all QuantumAlg.Components.Classical.Modular.NativePower.Bit.Execution
import all QuantumAlg.Components.Classical.Modular.NativePower.PowerSemantics
import all QuantumAlg.Components.Classical.Modular.NativePower.Preservation
import all QuantumAlg.Core.Execution.Classical.Workspace

/-!
# Full execution of modular power from a runtime modulus

The actual program has one concrete store update and a complete path record.
Its interpreter law preserves the entire quantum/reference block, the shared
service state and original history, including subnormalized mixtures. The
mathematical modulus is used only to identify actual stored inputs in proofs.
-/

namespace QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime

open Execution ClassicalAlgorithms.Modular

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width exponentWidth : Nat}

/-- The concrete body update and its complete five-stage path. -/
def powerBodyStep (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store (powerCtx ctx width)) :
    Store (powerCtx ctx width) × (powerBody (model := model) modulus base exponent output).Path :=
  let unpacked := BitWord.instructionStep (execution := model) (unpackBaseOp base) store
  let loaded := BitWord.instructionStep (execution := model) (copyModulusOp modulus) unpacked.1
  let initialized := BitWord.instructionStep (execution := model) (initializeOp ctx width) loaded.1
  let powered := foldStep (model := model)
    (wordRead (baseCell ctx width)) (wordRead (modulusCell ctx width))
    (accumulatorCell ctx width)
    (List.ofFn (fun index : Fin exponentWidth =>
      CInputRef.wordBitGet (underPower exponent width) index)) initialized.1
  let copied := BitWord.instructionStep (execution := model) (copyResultOp output) powered.1
  (copied.1, (unpacked.2, (loaded.2, (initialized.2, (powered.2, copied.2)))))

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

/-- Native modular power has the exact entered-body-exited store update on every full block. -/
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
  let modulusScope := Circuit.workspace (modulusCtx ctx width)
    (modulusCtx ctx width).canonicalFreshKey (.unsignedWord width)
    (modulusCtx ctx width).canonicalFreshKey_fresh baseScope
  let modulusUpdate : Store (modulusCtx ctx width) →
      Store (modulusCtx ctx width) × modulusScope.Path := fun store =>
    let next := baseUpdate (store.pushWorkspace (modulusCtx ctx width).canonicalFreshKey
      (.unsignedWord width) (modulusCtx ctx width).canonicalFreshKey_fresh)
    (Store.popWorkspace (modulusCtx ctx width).canonicalFreshKey (.unsignedWord width)
      (modulusCtx ctx width).canonicalFreshKey_fresh next.1, next.2)
  refine (Circuit.execute_workspace_mapClassical (environment := environment) ctx.canonicalFreshKey
    (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh modulusScope
    (fun entry => let next := modulusUpdate entry.1; ((next.1, entry.2), next.2))
    (fun reference {_} _ initial => ?_) Reference state).trans ?_
  · refine (Circuit.execute_workspace_mapClassical
      (environment := environment) (modulusCtx ctx width).canonicalFreshKey
      (.unsignedWord width) (modulusCtx ctx width).canonicalFreshKey_fresh baseScope
      (fun entry => let next := baseUpdate entry.1; ((next.1, entry.2), next.2))
      (fun reference' {_} _ initial' => ?_) reference initial).trans ?_
    · refine (Circuit.execute_workspace_mapClassical
        (environment := environment) (baseCtx ctx width).canonicalFreshKey
        (.unsignedWord width) (baseCtx ctx width).canonicalFreshKey_fresh inner
        (fun entry => let next := innerUpdate entry.1; ((next.1, entry.2), next.2))
        (fun reference'' {_} _ initial'' => nativePower_body_execute modulus base exponent output
          reference'' initial'') reference' initial').trans ?_
      congr 1
    · congr 1
  · congr 1

/-- The original intrinsic input is represented by the three actual caller reads. -/
def InputRepresents (spec : ModulusSpec width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth)) (store : Store ctx)
    (input : Pow.Input spec exponentWidth) : Prop :=
  store.read modulus = .unsignedWord spec.extendedWord ∧
    store.read base = .canonicalResidue input.base.toWord ∧
      store.read exponent = .unsignedWord input.exponent

private lemma oneValue (spec : ModulusSpec width) :
    CShape.wordOfNat width 1 = residueValue (Residue.one spec) := by
  apply congrArg CShape.Value.unsignedWord
  apply Fin.ext
  change 1 % 2 ^ width = (Residue.one spec).val
  rw [Residue.residueOne_val]
  exact Nat.mod_eq_of_lt ((modulusSpec_one_lt spec).trans_le spec.le_capacity)

/-- The actual initialized exponent fold reaches exactly the original intrinsic power. -/
lemma nativePower_initialized_fold_result (spec : ModulusSpec width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth)) (store : Store ctx)
    (input : Pow.Input spec exponentWidth)
    (represented : InputRepresents spec modulus base exponent store input) :
    ((foldStep (model := model) (wordRead (baseCell ctx width)) (wordRead (modulusCell ctx width))
      (accumulatorCell ctx width)
      (List.ofFn (fun index : Fin exponentWidth =>
        CInputRef.wordBitGet (underPower exponent width) index))
      (initializedStore modulus base (enterPower store width))).1).read
        (wordRead (accumulatorCell ctx width)) = residueValue (Pow.eval spec input) := by
  let initial := initializedStore modulus base (enterPower store width)
  let bits := List.ofFn (fun index : Fin exponentWidth =>
    CInputRef.wordBitGet (underPower exponent width) index)
  have baseValue : initial.read (wordRead (baseCell ctx width)) = residueValue input.base := by
    rw [initialized_base, represented.2.1]
    rfl
  have modulusValue := (initialized_modulus modulus base store).trans represented.1
  have accumulatorValue : initial.read (wordRead (accumulatorCell ctx width)) =
      residueValue (Residue.one spec) :=
    (initialized_accumulator modulus base store).trans (oneValue spec)
  have exponentValue : initial.read (underPower exponent width) = .unsignedWord input.exponent :=
    (initialized_read_original modulus base store exponent).trans
      represented.2.2
  have separation := nativePower_scope_separation ctx width
  have baseFree : (accumulatorCell ctx width).key ∉
      (wordRead (baseCell ctx width)).storageKeys :=
    fun present => separation.2.2 (List.mem_singleton.mp present)
  have modulusFree : (accumulatorCell ctx width).key ∉
      (wordRead (modulusCell ctx width)).storageKeys :=
    fun present => separation.2.1 (List.mem_singleton.mp present)
  have bitsFree : ∀ bit ∈ bits, (accumulatorCell ctx width).key ∉ bit.storageKeys := by
    intro bit present
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp present
    exact (nativePower_input_separation exponent width).2.2
  have actual := nativePower_fold_read_output (model := model) (wordRead (baseCell ctx width))
    (wordRead (modulusCell ctx width)) (accumulatorCell ctx width) bits
    baseFree modulusFree bitsFree initial
  have sampledBits : bits.map (fun bit => (initial.read bit).toBool) =
      List.ofFn (Pow.exponentBit input.exponent) := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext index
    change ((initial.read (underPower exponent width)).wordBitGet index).toBool = _
    rw [exponentValue]
    rfl
  rw [sampledBits, baseValue, modulusValue, accumulatorValue] at actual
  exact actual.trans (nativePower_math_fold spec input)

/-- The real final copy writes the source power into the original result cell under the scopes. -/
lemma nativePower_body_result (spec : ModulusSpec width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx)
    (input : Pow.Input spec exponentWidth)
    (represented : InputRepresents spec modulus base exponent store input) :
    ((powerBodyStep (model := model) modulus base exponent output (enterPower store width)).1).read
      (wordRead (writeUnderPower output width)) = residueValue (Pow.eval spec input) := by
  let powered := foldStep (model := model) (wordRead (baseCell ctx width))
    (wordRead (modulusCell ctx width))
    (accumulatorCell ctx width)
    (List.ofFn (fun index : Fin exponentWidth =>
      CInputRef.wordBitGet (underPower exponent width) index))
    (initializedStore modulus base (enterPower store width))
  change (powered.1.applyOp (copyResultOp output)).read
    (.storage (copyResultOp output).outputRef.toCStorageRef) = _
  rw [Store.read_applyOp_output]
  exact nativePower_initialized_fold_result (model := model) spec modulus base exponent store input
    represented

/-- Releasing only the real scratch cells preserves the exact modular-power result. -/
lemma nativePower_into_result (spec : ModulusSpec width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx)
    (input : Pow.Input spec exponentWidth)
    (represented : InputRepresents spec modulus base exponent store input) :
    ((intoStep (model := model) modulus base exponent output store).1).read (wordRead output) =
      residueValue (Pow.eval spec input) := by
  unfold intoStep
  rw [nativePower_leavePower_read, ← nativePower_writeUnderPower_read]
  exact nativePower_body_result (model := model) spec modulus base exponent output store input
    represented

/-- The actual written natural value is the original modular power of the stored source input. -/
lemma nativePower_into_toNat (spec : ModulusSpec width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx)
    (input : Pow.Input spec exponentWidth)
    (represented : InputRepresents spec modulus base exponent store input) :
    (((intoStep (model := model) modulus base exponent output store).1).read
      (wordRead output)).toNat =
      input.base.val ^ input.exponent.val % spec.modulus := by
  rw [nativePower_into_result (model := model) spec modulus base exponent output store input
    represented]
  rfl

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
    rw [nativePower_underPower_keys]
    exact separate
  have accumulatorFree := (nativePower_input_separation other width).2.2
  unfold intoStep
  rw [nativePower_leavePower_read]
  unfold powerBodyStep
  simp only [BitWord.instructionStep]
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (copyResultOp output)
    (underPower other width) oldFree]
  rw [nativePower_fold_read_other (model := model) _ _ _ _ (underPower other width) accumulatorFree]
  exact initialized_read_original modulus base store other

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

end QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime
