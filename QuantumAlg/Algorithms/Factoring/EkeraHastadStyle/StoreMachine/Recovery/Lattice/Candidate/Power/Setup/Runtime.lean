/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Power.Setup.Correctness
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed.Agreement
import all QuantumAlg.Core.Execution.Store.Ext

/-! # Shared recovery inputs computed from the actual borrowed modulus -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeCandidateModularSetup

open Execution ClassicalAlgorithms.Modular
open ClassicalRoutines.Modular.NativePower

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel}
  {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {N sourceWidth : Nat}

private def copyModulus (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) :=
  ClassicalOp.wordResize sourceWidth (modulusBits N + 1) ctx modulus refs.modulus

private def resizeExponent (refs : Refs ctx N) :=
  ClassicalOp.wordResize (modulusBits N + 1) (modulusBits N) ctx
    (writeInput refs.modulus) refs.targetExponent

private def decrementExponent (refs : Refs ctx N) :=
  ClassicalOp.wordUnary .decrement (modulusBits N) ctx
    (writeInput refs.targetExponent) refs.targetExponent

private def halveExponent (refs : Refs ctx N) :=
  ClassicalOp.wordUnary .shiftRight (modulusBits N) ctx
    (writeInput refs.targetExponent) refs.targetExponent

/-- Two copies and two unary operations retain the original modulus and exponent widths. -/
def runtimePrepareInto (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) : Circuit model ctx ctx :=
  (BitWord.instruction (execution := model) (packOp refs)).seq
    ((BitWord.instruction (execution := model) (copyModulus modulus refs)).seq
      ((BitWord.instruction (execution := model) (resizeExponent refs)).seq
        ((BitWord.instruction (execution := model) (decrementExponent refs)).seq
          (BitWord.instruction (execution := model) (halveExponent refs)))))

/-- The chronological instruction paths and returned store of the native preparation. -/
def runtimePrepareStep (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (before : Store ctx) :
    Store ctx × (runtimePrepareInto (model := model) modulus refs).Path :=
  let packed := BitWord.instructionStep (execution := model) (packOp refs) before
  let copied := BitWord.instructionStep (execution := model) (copyModulus modulus refs) packed.1
  let resized := BitWord.instructionStep (execution := model) (resizeExponent refs) copied.1
  let decreased := BitWord.instructionStep (execution := model) (decrementExponent refs) resized.1
  let halved := BitWord.instructionStep (execution := model) (halveExponent refs) decreased.1
  (halved.1, (packed.2, (copied.2, (resized.2, (decreased.2, halved.2)))))

/-- Target powering reads the modulus just written from the actual caller reference. -/
def runtimeSetupInto (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) : Circuit model ctx ctx :=
  (runtimePrepareInto modulus refs).seq
    (Runtime.Borrowed.into (model := model) (writeInput refs.modulus)
      (writeInput refs.generator) (writeInput refs.targetExponent) refs.targetPower)

/-- The exact real setup result and both chronological paths. -/
def runtimeSetupStep (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (before : Store ctx) :
    Store ctx × (runtimeSetupInto (model := model) modulus refs).Path :=
  let prepared := runtimePrepareStep (model := model) modulus refs before
  let powered := Runtime.Borrowed.intoStep (model := model) (writeInput refs.modulus)
    (writeInput refs.generator) (writeInput refs.targetExponent) refs.targetPower prepared.1
  (powered.1, (prepared.2, powered.2))

private lemma runtimePrepare_execute (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (runtimePrepareInto modulus refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := runtimePrepareStep (model := model) modulus refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  simp only [runtimePrepareInto, Circuit.execute_seq, BitWord.bitWord_instruction_execute,
    State.mapHistory, ExecutionState.executionState_mapClassical_comp_instances]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Actual setup executes its true record on every incoming history and reference block. -/
lemma runtimeSetup_execute (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (runtimeSetupInto modulus refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := runtimeSetupStep (model := model) modulus refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine (Circuit.execute_seq_mapClassical (environment := environment) _ _
    (fun before =>
      let actual := runtimePrepareStep (model := model) modulus refs before.1
      ((actual.1, before.2), actual.2))
    (fun before =>
      let actual := Runtime.Borrowed.intoStep (model := model) (writeInput refs.modulus)
        (writeInput refs.generator) (writeInput refs.targetExponent) refs.targetPower before.1
      ((actual.1, before.2), actual.2))
    (fun reference _history _ current => runtimePrepare_execute modulus refs reference current)
    (fun reference _history _ current =>
      Runtime.Borrowed.nativePower_into_execute (writeInput refs.modulus)
        (writeInput refs.generator) (writeInput refs.targetExponent) refs.targetPower
        reference current)
    Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

private def exponentStore (refs : Refs ctx N) (loaded : Store ctx) : Store ctx :=
  ((loaded.applyOp (resizeExponent refs)).applyOp (decrementExponent refs)).applyOp
    (halveExponent refs)

private lemma unsigned_eq {width : Nat} {left right : CShape.Word width}
    (value : left.toNat = right.toNat) : left = right := by
  cases left with
  | unsignedWord left =>
    cases right with
    | unsignedWord right => exact congrArg CShape.Value.unsignedWord (Fin.ext value)

/-- Even at the equal-capacity endpoint, the actual narrow decrement gives the full N - 1. -/
private lemma narrow_decrement (input : Input N) :
    (N % 2 ^ modulusBits N + 2 ^ modulusBits N - 1 % 2 ^ modulusBits N) %
      2 ^ modulusBits N = N - 1 := by
  let capacity := 2 ^ modulusBits N
  have enough : N ≤ capacity := input.samplerInput.register_fits
  have nontrivial := input.modulus_gt_one
  have oneFits : 1 < capacity := by omega
  change (N % capacity + capacity - 1 % capacity) % capacity = N - 1
  rw [Nat.mod_eq_of_lt oneFits]
  have below : N - 1 < capacity := by omega
  rcases Nat.eq_or_lt_of_le enough with same | smaller
  · have wraps : N % capacity = 0 := by rw [same, Nat.mod_self]
    rw [wraps, Nat.zero_add, Nat.mod_eq_of_lt (by omega : capacity - 1 < capacity), ← same]
  · have offset : N + capacity - 1 = N - 1 + capacity := by omega
    rw [Nat.mod_eq_of_lt smaller, offset, Nat.add_mod_right, Nat.mod_eq_of_lt below]

omit [BitWord.Selected model] in
private lemma exponentStore_agrees (input : Input N) (refs : Refs ctx N)
    (loaded : Store ctx) (source : (loaded.read (writeInput refs.modulus)).toNat = N) :
    exponentStore refs loaded =
      loaded.write refs.targetExponent (CShape.wordOfNat (modulusBits N) (RSA.targetExponent N)) :=
  by
    apply Store.store_eq_write_of_read_frame
    · let resized := loaded.applyOp (resizeExponent refs)
      let decreased := resized.applyOp (decrementExponent refs)
      have sized : (resized.read (writeInput refs.targetExponent)).toNat = N % 2 ^ modulusBits N :=
        (congrArg CShape.Value.toNat (Store.read_applyOp_output loaded (resizeExponent refs))).trans
          (by change (loaded.read (writeInput refs.modulus)).toNat % 2 ^ modulusBits N = _
              rw [source])
      have smaller : (decreased.read (writeInput refs.targetExponent)).toNat = N - 1 := by
        refine (congrArg CShape.Value.toNat
          (Store.read_applyOp_output resized (decrementExponent refs))).trans ?_
        change ((resized.read (writeInput refs.targetExponent)).toNat + 2 ^ modulusBits N -
          1 % 2 ^ modulusBits N) % 2 ^ modulusBits N = N - 1
        rw [sized]
        exact narrow_decrement input
      apply unsigned_eq
      refine (congrArg CShape.Value.toNat
        (Store.read_applyOp_output decreased (halveExponent refs))).trans ?_
      change ((decreased.read (writeInput refs.targetExponent)).toNat / 2) %
        2 ^ modulusBits N = RSA.targetExponent N % 2 ^ modulusBits N
      rw [smaller, RSA.targetExponent]
    · intro shape other different
      have avoids : refs.targetExponent.key ∉ (CInputRef.storage other).storageKeys := by
        simpa only [CInputRef.storageKeys, List.mem_singleton] using different
      exact (Store.read_applyOp_of_not_mem_storageKeys _ (halveExponent refs) _ avoids).trans
        ((Store.read_applyOp_of_not_mem_storageKeys _ (decrementExponent refs) _ avoids).trans
          (Store.read_applyOp_of_not_mem_storageKeys _ (resizeExponent refs) _ avoids))

private lemma runtimePrepare_store_agrees (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth)) (refs : Refs ctx N)
    (before : Store ctx) (stored : (before.read modulus).toNat = N)
    (free : refs.generator.key ∉ modulus.storageKeys) :
    (runtimePrepareStep (model := model) modulus refs before).1 =
      (prepareStep (model := model) refs before).1 := by
  let packed := before.applyOp (packOp refs)
  let loaded := packed.applyOp (copyModulus modulus refs)
  have copied : (loaded.read (writeInput refs.modulus)).toNat = N := by
    have value := Store.read_applyOp_of_not_mem_storageKeys before (packOp refs) modulus free
    refine (congrArg CShape.Value.toNat
      (Store.read_applyOp_output packed (copyModulus modulus refs))).trans ?_
    change (packed.read modulus).toNat % 2 ^ (modulusBits N + 1) = N
    rw [value, stored, Nat.mod_eq_of_lt (modulus_fits input)]
  have same : loaded = packed.write refs.modulus (CShape.wordOfNat (modulusBits N + 1) N) := by
    change packed.write refs.modulus ((copyModulus modulus refs).eval (packed.read modulus)) = _
    apply congrArg (packed.write refs.modulus)
    apply unsigned_eq
    change ((copyModulus modulus refs).eval (packed.read modulus)).toNat =
      N % 2 ^ (modulusBits N + 1)
    exact ((congrArg CShape.Value.toNat
      (Store.read_applyOp_output packed (copyModulus modulus refs))).symm.trans copied).trans
        (Nat.mod_eq_of_lt (modulus_fits input)).symm
  change exponentStore refs loaded = (exponentStep refs (modulusStep refs packed).1).1
  rw [exponentStore_agrees input refs loaded copied, same, exponentStep, modulusStep,
    ClassicalRoutines.ConstantWord.constantWord_fold_store,
    ClassicalRoutines.ConstantWord.constantWord_fold_store]

/-- The full runtime setup specializes to the complete original mathematical store update. -/
lemma runtimeSetup_store_agrees (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth)) (refs : Refs ctx N)
    (separation : Separation refs) (before : Store ctx)
    (stored : (before.read modulus).toNat = N)
    (free : refs.generator.key ∉ modulus.storageKeys) :
    (runtimeSetupStep (model := model) modulus refs before).1 =
      (setupStep (model := model) input refs before).1 := by
  have agreement := runtimePrepare_store_agrees (model := model) input modulus refs before
    stored free
  have initialized := (prepareInto_correct (model := model) input refs separation before).modulus
  have represented : ((prepareStep (model := model) refs before).1.read
      (writeInput refs.modulus)) = .unsignedWord (modulusSpec input).extendedWord :=
    unsigned_eq initialized
  simp only [runtimeSetupStep, setupStep, powerStep, agreement]
  exact Runtime.Borrowed.into_store_agrees (modulusSpec input) (writeInput refs.modulus)
    (writeInput refs.generator) (writeInput refs.targetExponent) refs.targetPower
    (prepareStep (model := model) refs before).1 represented

/-- The same four recovery destinations delimit all actual caller-visible mutations. -/
lemma runtimeSetup_callerFrame (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (before : Store ctx) :
    CallerFrame refs before (runtimeSetupStep (model := model) modulus refs before).1 := by
  intro shape other avoids
  let packed := before.applyOp (packOp refs)
  let loaded := packed.applyOp (copyModulus modulus refs)
  let resized := loaded.applyOp (resizeExponent refs)
  let decreased := resized.applyOp (decrementExponent refs)
  let prepared := decreased.applyOp (halveExponent refs)
  calc
    _ = prepared.read other :=
      Runtime.Borrowed.nativePower_into_read_other (model := model) (writeInput refs.modulus)
        (writeInput refs.generator) (writeInput refs.targetExponent) refs.targetPower
        prepared other (avoids .targetPower)
    _ = decreased.read other :=
      Store.read_applyOp_of_not_mem_storageKeys _ (halveExponent refs) _ (avoids .targetExponent)
    _ = resized.read other :=
      Store.read_applyOp_of_not_mem_storageKeys _ (decrementExponent refs) _
        (avoids .targetExponent)
    _ = loaded.read other :=
      Store.read_applyOp_of_not_mem_storageKeys _ (resizeExponent refs) _ (avoids .targetExponent)
    _ = packed.read other :=
      Store.read_applyOp_of_not_mem_storageKeys _ (copyModulus modulus refs) _ (avoids .modulus)
    _ = before.read other :=
      Store.read_applyOp_of_not_mem_storageKeys _ (packOp refs) _ (avoids .generator)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeCandidateModularSetup
