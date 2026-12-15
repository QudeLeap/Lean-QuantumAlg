/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.HalfOrder.GCD.Adjacent.Correctness
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Preservation
import all QuantumAlg.Core.Execution.Classical.Composition.Record

/-!
# Actual adjacent GCD of the stored half power and the original modulus

Both candidates use the genuine widened predecessor or successor. The paid
lexical GCD then reads the same modulus. No initialized constant modulus is
introduced into either candidate path.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

private abbrev operands (refs : Refs ctx width) : CInputRef ctx
    (NumberTheory.GCD.operandShape (width + 1)) :=
  .product (read refs.adjacent) refs.modulus

private abbrev widenAdjacent (refs : Refs ctx width) (successor : Bool) : Circuit model ctx ctx :=
  FactorRecovery.NativeAdjacentWord.code successor (read refs.halfPower) refs.adjacent

private abbrev adjacentStep (refs : Refs ctx width) (successor : Bool) :=
  FactorRecovery.NativeAdjacentWord.step (model := model) successor
    (read refs.halfPower) refs.adjacent

private abbrev gcd (refs : Refs ctx width) : Circuit model ctx ctx :=
  NumberTheory.GCD.lexicalBody (operands refs) refs.candidate

private abbrev gcdStep (refs : Refs ctx width) :=
  NumberTheory.GCD.lexicalStep (model := model) (operands refs) refs.candidate

/-- Complete actual chronological record of widening, clearing and executing the GCD. -/
def adjacentGCDStep (refs : Refs ctx width) (successor : Bool) (store : Store ctx) :
    Store ctx × (adjacentGCD (model := model) refs successor).Path :=
  let adjacent := adjacentStep (model := model) refs successor store
  let cleared := BitWord.instructionStep (execution := model) (clearWord refs.candidate) adjacent.1
  let result := gcdStep (model := model) refs cleared.1
  (result.1, (adjacent.2, (cleared.2, result.2)))

/-- Both real candidate paths keep every external Reference entry and actual trace label. -/
lemma adjacentGCD_execute (refs : Refs ctx width) (successor : Bool)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (adjacentGCD (model := model) refs successor).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := adjacentGCDStep (model := model) refs successor entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  let reset := clear (model := model) refs.candidate
  let compute := gcd (model := model) refs
  let resetStep := BitWord.instructionStep (execution := model) (clearWord refs.candidate)
  let tail := Circuit.sequenceStoreRecord reset compute resetStep (gcdStep (model := model) refs)
  refine Circuit.execute_sequenceStoreRecord (widenAdjacent refs successor)
    (.seq reset compute) environment (adjacentStep refs successor) tail
    (fun reference _ _ input => FactorRecovery.NativeAdjacentWord.code_execute successor
      (read refs.halfPower) refs.adjacent (environment := environment) reference input)
    ?_ Reference state
  intro reference history _ input
  exact Circuit.execute_sequenceStoreRecord reset compute environment resetStep
    (gcdStep (model := model) refs)
    (fun _ _ _ current =>
      BitWord.bitWord_instruction_execute (clearWord refs.candidate) environment current)
    (fun localReference _ _ current => NumberTheory.GCD.gcdLexical_execute
      (operands refs) refs.candidate (environment := environment) localReference current)
    reference input

private lemma gcd_value (a b : CShape.Word (width + 1)) :
    (encodeWord (ClassicalAlgorithms.NumberTheory.GCD.eval
      (NumberTheory.GCD.decodeOperands (.product a b)))).toNat = Nat.gcd a.toNat b.toNat := by
  cases a with
  | unsignedWord left =>
    cases b with
    | unsignedWord right => rfl

/-- The actual candidate register stores the corresponding natural GCD exactly. -/
lemma adjacentGCD_result (refs : Refs ctx width) (successor : Bool) (store : Store ctx)
    (adjacentFree : refs.adjacent.key ∉ refs.modulus.storageKeys)
    (candidateFree : refs.candidate.key ∉ (operands refs).storageKeys) :
    ((adjacentGCDStep (model := model) refs successor store).1.read (read refs.candidate)).toNat =
      Nat.gcd (if successor then (store.read (read refs.halfPower)).toNat + 1
        else (store.read (read refs.halfPower)).toNat - 1) (store.read refs.modulus).toNat := by
  let adjacent := (adjacentStep (model := model) refs successor store).1
  let cleared := adjacent.applyOp (clearWord refs.candidate)
  have zero : (cleared.read (read refs.candidate)).toNat = 0 :=
    (congrArg CShape.Value.toNat
      (Store.read_applyOp_output adjacent (clearWord refs.candidate))).trans
      (FactorRecovery.NativeAdjacentWord.selfXor_toNat (adjacent.read (read refs.candidate)))
  have kept : cleared.read (operands refs) = adjacent.read (operands refs) :=
    Store.read_applyOp_of_not_mem_storageKeys adjacent (clearWord refs.candidate) _
      candidateFree
  have candidate := NumberTheory.GCD.gcdLexical_read_result (model := model)
    (operands refs) refs.candidate cleared zero
  refine (congrArg CShape.Value.toNat candidate).trans ?_
  rw [kept]
  refine (gcd_value (adjacent.read (read refs.adjacent)) (adjacent.read refs.modulus)).trans ?_
  exact congrArg₂ Nat.gcd
    (FactorRecovery.NativeAdjacentWord.result_toNat (model := model) successor
      (read refs.halfPower) refs.adjacent store)
    (congrArg CShape.Value.toNat (FactorRecovery.NativeAdjacentWord.read_other (model := model)
      successor (read refs.halfPower) refs.adjacent refs.modulus adjacentFree store))

/-- Only the actual adjacent and candidate destinations can affect older reads. -/
lemma adjacentGCD_read_other (refs : Refs ctx width) (successor : Bool) (store : Store ctx)
    {shape : CShape} (observed : CInputRef ctx shape)
    (adjacentFree : refs.adjacent.key ∉ observed.storageKeys)
    (candidateFree : refs.candidate.key ∉ observed.storageKeys) :
    (adjacentGCDStep (model := model) refs successor store).1.read observed =
      store.read observed := by
  let adjacent := (adjacentStep (model := model) refs successor store).1
  let cleared := adjacent.applyOp (clearWord refs.candidate)
  exact (NumberTheory.GCD.gcdLexical_read_other (model := model) (operands refs)
    refs.candidate observed candidateFree cleared).trans
      ((Store.read_applyOp_of_not_mem_storageKeys adjacent (clearWord refs.candidate)
        observed candidateFree).trans (FactorRecovery.NativeAdjacentWord.read_other (model := model)
        successor (read refs.halfPower) refs.adjacent observed adjacentFree store))

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery
