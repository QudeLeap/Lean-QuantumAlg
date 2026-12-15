/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Program
import all QuantumAlg.Core.Execution.Store.Read

/-! # The actual word instructions implement the adjacent-block reduction -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Registers

open Execution

noncomputable section

variable {extra : Nat} {ctx : RuntimeCtx .quantum} (regs : Registers extra ctx)

/-- Only the shifted word and accumulator are written during the arithmetic stages. -/
def Outside {shape : CShape} (input : CInputRef ctx shape) : Prop :=
  regs.accumulator.key ∉ input.storageKeys ∧ regs.shifted.key ∉ input.storageKeys

/-- Each divisor is generated once by the enclosing lexical scope. -/
def distance {count : Nat} (index : Fin count) : Nat := 2 ^ (index.val + 1)

structure Ready (store : Store ctx) : Prop where
  distinct : regs.shifted.key ≠ regs.accumulator.key
  outside : ∀ i, regs.Outside (regs.divisor i)
  divisorValue : ∀ i, (store.read (regs.divisor i)).toNat = 2 ^ distance i

structure Result (before after : Store ctx) (x : Nat) : Prop where
  read : (after.read regs.current).toNat = x
  frame : ∀ {shape : CShape} (input : CInputRef ctx shape), regs.Outside input →
    after.read input = before.read input

def shiftStore (store : Store ctx) : Store ctx :=
  (store.applyOp regs.shiftOp).applyOp regs.xorOp

def divideStore (store : Store ctx) (index : Fin (passes extra)) : Store ctx :=
  (store.applyOp (regs.divideOp index)).applyOp regs.xorOp

private lemma load_result (table : CInputRef ctx (.unsignedWord (extra + 3))) (store : Store ctx) :
    regs.Result store (store.applyOp (regs.loadOp table))
      ((store.read table).toNat &&& (store.read regs.mask).toNat) := by
  constructor
  · simp only [Store.applyOp, loadOp, current, ClassicalOp.outputRef, Store.read_write_same,
      ClassicalOp.inputRef, ClassicalOp.eval_wordBinary]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left (store.read table).toNat_lt)
  · exact fun input separate =>
      Store.read_applyOp_of_not_mem_storageKeys store (regs.loadOp table) input separate.1

private lemma xor_result {before shifted : Store ctx} {x distance : Nat}
    (currentValue : (shifted.read regs.current).toNat = x)
    (shiftedValue : (shifted.read (.storage regs.shifted.toCStorageRef)).toNat = x >>> distance)
    (frame : ∀ {shape : CShape} (input : CInputRef ctx shape), regs.Outside input →
      shifted.read input = before.read input) :
    regs.Result before (shifted.applyOp regs.xorOp) (combine x distance) := by
  constructor
  · have bound : x < 2 ^ (extra + 3) := currentValue ▸ (shifted.read regs.current).toNat_lt
    simp only [Store.applyOp, xorOp, current, ClassicalOp.outputRef, Store.read_write_same,
      ClassicalOp.inputRef, ClassicalOp.eval_wordBinary]
    change ((shifted.read regs.current).toNat ^^^
      (shifted.read (.storage regs.shifted.toCStorageRef)).toNat) % 2 ^ (extra + 3) = _
    rw [currentValue, shiftedValue]
    exact Nat.mod_eq_of_lt (combine_lt bound distance)
  · intro shape input separate
    exact (Store.read_applyOp_of_not_mem_storageKeys shifted regs.xorOp input
      separate.1).trans (frame input separate)

variable {regs} {before store : Store ctx} {x : Nat}

private lemma Result.shift (result : regs.Result before store x)
    (ready : regs.Ready before) :
    regs.Result before (regs.shiftStore store) (combine x 1) := by
  apply regs.xor_result
  · exact (congrArg CShape.Value.toNat
      (Store.read_write_other store regs.shifted regs.accumulator.toCStorageRef _
        ready.distinct)).trans result.read
  · simp only [Store.applyOp, shiftOp, ClassicalOp.outputRef, Store.read_write_same,
      ClassicalOp.inputRef, ClassicalOp.eval_wordUnary]
    change ((store.read regs.current).toNat / 2) % 2 ^ (extra + 3) = _
    rw [Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (store.read regs.current).toNat_lt),
      result.read, Nat.shiftRight_eq_div_pow]
  · intro shape input separate
    exact (Store.read_applyOp_of_not_mem_storageKeys store regs.shiftOp input
      separate.2).trans (result.frame input separate)

private lemma Result.divide (result : regs.Result before store x)
    (ready : regs.Ready before) (index : Fin (passes extra)) :
    regs.Result before (regs.divideStore store index) (combine x (distance index)) := by
  apply regs.xor_result
  · exact (congrArg CShape.Value.toNat
      (Store.read_write_other store regs.shifted regs.accumulator.toCStorageRef _
        ready.distinct)).trans result.read
  · simp only [Store.applyOp, divideOp, ClassicalOp.outputRef, Store.read_write_same,
      ClassicalOp.inputRef, ClassicalOp.eval_wordBinary]
    change ((store.read regs.current).toNat / (store.read (regs.divisor index)).toNat) %
      2 ^ (extra + 3) = _
    rw [Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (store.read regs.current).toNat_lt),
      result.read, result.frame _ (ready.outside index), ready.divisorValue,
      Nat.shiftRight_eq_div_pow]
  · intro shape input separate
    exact (Store.read_applyOp_of_not_mem_storageKeys store (regs.divideOp index) input
      separate.2).trans (result.frame input separate)

variable {oracles : OracleModel} {services : ClassicalOracleModel}

private lemma stages_result (ready : regs.Ready store)
    (table : CInputRef ctx (.unsignedWord (extra + 3))) (n : Nat) (le : n ≤ passes extra) :
    regs.Result store
      ((regs.stages (oracles := oracles) (services := services) table n le).record store).1
      (foldWord ((store.read table).toNat &&& (store.read regs.mask).toNat) (n + 1)) := by
  induction n with
  | zero => exact (regs.load_result table store).shift ready
  | succ n ih => exact (ih (by omega)).divide ready ⟨n, le⟩

/-- The arithmetic stages preserve every key outside the two active registers. -/
lemma foldedStore_result (ready : regs.Ready store)
    (table : CInputRef ctx (.unsignedWord (extra + 3))) :
    regs.Result store ((regs.stages (oracles := oracles) (services := services)
      table (passes extra) le_rfl).record store).1
        (foldWord ((store.read table).toNat &&& (store.read regs.mask).toNat)
          (rounds (extra + 3))) := by
  rw [← passes_succ]
  exact stages_result ready table _ _

/-- The chronological record performs the computed word update and both final writes. -/
lemma program_store (parity temporary : CWriteRef ctx .bit)
    (table : CInputRef ctx (.unsignedWord (extra + 3))) :
    ((regs.program (oracles := oracles) (services := services)
      table parity temporary).record store).1 =
        (((regs.stages (oracles := oracles) (services := services)
          table (passes extra) le_rfl).record store).1.applyOp
            (regs.saveOp temporary)).applyOp (regs.outputOp parity temporary) := rfl

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Registers
