/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed.Execution
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Agreement
import all QuantumAlg.Core.Execution.Store.Ext

/-! # Exact store agreement with the established modular-power implementation -/

namespace QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime.Borrowed

open Execution ClassicalAlgorithms.Modular

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width exponentWidth : Nat}

private def exponentBits (exponent : CShape.Value (.unsignedWord exponentWidth)) : List Bool :=
  List.ofFn (fun index : Fin exponentWidth => (exponent.wordBitGet index).toBool)

private lemma fold_value (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (accumulator : CWriteRef ctx (.unsignedWord width))
    (baseFree : accumulator.key ∉ base.storageKeys)
    (modulusFree : accumulator.key ∉ modulus.storageKeys)
    (exponentFree : accumulator.key ∉ exponent.storageKeys) (store : Store ctx) :
    ((foldStep (model := model) base modulus accumulator
      (List.ofFn (fun index : Fin exponentWidth => CInputRef.wordBitGet exponent index))
      store).1).read (wordRead accumulator) =
    (exponentBits (store.read exponent)).foldl (bitValue (store.read base) (store.read modulus))
      (store.read (wordRead accumulator)) := by
  let bits := List.ofFn (fun index : Fin exponentWidth => CInputRef.wordBitGet exponent index)
  have bitsFree : ∀ operand ∈ bits, accumulator.key ∉ operand.storageKeys := by
    intro operand member
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
    exact exponentFree
  have observed : bits.map (fun bit => (store.read bit).toBool) =
      exponentBits (store.read exponent) := by
    dsimp only [bits, exponentBits]
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext index
    rfl
  rw [← observed]
  exact nativePower_fold_read_output (model := model) base modulus accumulator bits
    baseFree modulusFree bitsFree store

private def outputValue (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth)) (store : Store ctx) :
    CShape.Value (.unsignedWord width) :=
  (exponentBits (store.read exponent)).foldl
    (bitValue (CShape.unpackCanonicalResidue width (store.read base)) (store.read modulus))
    (CShape.wordOfNat width 1)

private lemma borrowed_result (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) :
    ((intoStep (model := model) modulus base exponent output store).1).read
      (wordRead output) = outputValue modulus base exponent store := by
  let prepared := initializedStore base (enterPower store width)
  let powered := foldStep (model := model) (wordRead (baseCell ctx width))
    (underPower modulus width) (accumulatorCell ctx width)
    (List.ofFn (fun index : Fin exponentWidth =>
      CInputRef.wordBitGet (underPower exponent width) index)) prepared
  unfold intoStep
  rw [leavePower_read, ← writeUnderPower_read]
  change (powered.1.applyOp (copyResultOp output)).read
    (.storage (copyResultOp output).outputRef.toCStorageRef) = _
  rw [Store.read_applyOp_output]
  have baseFree : (accumulatorCell ctx width).key ∉ (wordRead (baseCell ctx width)).storageKeys :=
    fun present => accumulator_ne_base ctx width (List.mem_singleton.mp present)
  have evaluated := fold_value (model := model) (wordRead (baseCell ctx width))
    (underPower modulus width) (underPower exponent width) (accumulatorCell ctx width)
    baseFree (input_separation modulus width).2 (input_separation exponent width).2 prepared
  unfold prepared at evaluated
  rw [initialized_base, initialized_read_original base store modulus,
    initialized_read_original base store exponent, initialized_accumulator] at evaluated
  exact evaluated

private lemma copied_result (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) :
    ((Runtime.intoStep (model := model) modulus base exponent output store).1).read
      (wordRead output) = outputValue modulus base exponent store := by
  let prepared := Runtime.initializedStore modulus base (NativePower.enterPower store width)
  let powered := foldStep (model := model) (wordRead (NativePower.baseCell ctx width))
    (wordRead (NativePower.modulusCell ctx width)) (NativePower.accumulatorCell ctx width)
    (List.ofFn (fun index : Fin exponentWidth =>
      CInputRef.wordBitGet (NativePower.underPower exponent width) index)) prepared
  unfold Runtime.intoStep
  rw [nativePower_leavePower_read, ← nativePower_writeUnderPower_read]
  change (powered.1.applyOp (NativePower.copyResultOp output)).read
    (.storage (NativePower.copyResultOp output).outputRef.toCStorageRef) = _
  rw [Store.read_applyOp_output]
  have distinct := nativePower_scope_separation ctx width
  have baseFree : (NativePower.accumulatorCell ctx width).key ∉
      (wordRead (NativePower.baseCell ctx width)).storageKeys :=
    fun present => distinct.2.2 (List.mem_singleton.mp present)
  have modulusFree : (NativePower.accumulatorCell ctx width).key ∉
      (wordRead (NativePower.modulusCell ctx width)).storageKeys :=
    fun present => distinct.2.1 (List.mem_singleton.mp present)
  have evaluated := fold_value (model := model) (wordRead (NativePower.baseCell ctx width))
    (wordRead (NativePower.modulusCell ctx width)) (NativePower.underPower exponent width)
    (NativePower.accumulatorCell ctx width) baseFree modulusFree
    (nativePower_input_separation exponent width).2.2 prepared
  unfold prepared at evaluated
  rw [Runtime.initialized_base, Runtime.initialized_modulus,
    Runtime.initialized_read_original modulus base store exponent,
    Runtime.initialized_accumulator] at evaluated
  exact evaluated

/-- The direct read agrees on the complete caller store even for arbitrary stored operands. -/
lemma into_store_agrees_runtime (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx) :
    (intoStep (model := model) modulus base exponent output store).1 =
      (Runtime.intoStep (model := model) modulus base exponent output store).1 := by
  have written := borrowed_result (model := model) modulus base exponent output store
  have copied := copied_result (model := model) modulus base exponent output store
  have first := Store.store_eq_write_of_read_frame _ _ output _ written (fun input different =>
    nativePower_into_read_other (model := model) modulus base exponent output store
      (.storage input) (fun present => different (List.mem_singleton.mp present)))
  have second := Store.store_eq_write_of_read_frame _ _ output _ copied (fun input different =>
    Runtime.nativePower_into_read_other (model := model) modulus base exponent output store
      (.storage input) (fun present => different (List.mem_singleton.mp present)))
  exact first.trans second.symm

/-- Agreement with constant-modulus semantics needs only that the original read is represented. -/
lemma into_store_agrees (spec : ModulusSpec width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx)
    (represented : store.read modulus = .unsignedWord spec.extendedWord) :
    (intoStep (model := model) modulus base exponent output store).1 =
      (NativePower.intoStep (model := model) spec base exponent output store).1 :=
  (into_store_agrees_runtime (model := model) modulus base exponent output store).trans
    (Runtime.into_store_agrees (model := model) spec modulus base exponent output store represented)

end

end QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime.Borrowed
