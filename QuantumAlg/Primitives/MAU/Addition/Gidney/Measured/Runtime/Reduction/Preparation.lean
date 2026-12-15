/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Comparison.Complete.Resources

/-!
# Actual scratch preparation for a measured modular row

Two paid instructions clear a real word and test the actual offset. The
nonzero arm subsequently writes the actual modulus-minus-offset threshold.
Only structural separation is required of these supplied scratch ports.
The surrounding allocator must establish that separation from fresh keys.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction

noncomputable section

open Execution ClassicalRoutines.CounterDispatch

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

/-- Two actual word cells and one actual bit, reused chronologically by the row. -/
structure Scratch (ctx : RuntimeCtx .quantum) (width : Nat) where
  threshold : CWriteRef ctx (.unsignedWord width)
  negative : CWriteRef ctx (.unsignedWord width)
  isZero : CWriteRef ctx .bit

variable {width : Nat} {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

private abbrev Model : ExecutionModel :=
  .quantum AlgorithmGate.model oracles BitWord.model services

/-- Read the same threshold cell that the paid subtraction really writes. -/
def Scratch.thresholdRead (scratch : Scratch ctx width) : CInputRef ctx (.unsignedWord width) :=
  .storage scratch.threshold.toCStorageRef

/-- The second adder reads the first comparison's actual returned negative scratch. -/
def Scratch.negativeRead (scratch : Scratch ctx width) : CInputRef ctx (.unsignedWord width) :=
  .storage scratch.negative.toCStorageRef

/-- Both whole arms read the actual bit written by the paid equality instruction. -/
def Scratch.zeroRead (scratch : Scratch ctx width) : CInputRef ctx .bit :=
  .storage scratch.isZero.toCStorageRef

/-- Clear from the actual modulus and test the actual offset on the same resulting Store. -/
def test (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width) :
    Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  (Native.leaf (Comparison.clearOp modulus scratch.negative)).seq
    (Native.leaf (Comparison.zeroOp offset scratch.negative scratch.isZero))

/-- The complete record retains both actual classical outputs and the resulting full Store. -/
def testRecord (modulus offset : CInputRef ctx (.unsignedWord width))
    (scratch : Scratch ctx width) : Store ctx → Store ctx ×
      (test (oracles := oracles) (services := services) modulus offset scratch).Path :=
  Circuit.sequenceStoreRecord
    (Native.leaf (model := Model (oracles := oracles) (services := services))
      (allowAllocation := false) (Comparison.clearOp modulus scratch.negative))
    (Native.leaf (model := Model (oracles := oracles) (services := services))
      (allowAllocation := false) (Comparison.zeroOp offset scratch.negative scratch.isZero))
    (Native.step (model := Model (oracles := oracles) (services := services))
      (allowAllocation := false) (Comparison.clearOp modulus scratch.negative))
    (Native.step (model := Model (oracles := oracles) (services := services))
      (allowAllocation := false) (Comparison.zeroOp offset scratch.negative scratch.isZero))

/-- These two writes preserve the full original joint state and chronological history. -/
lemma test_execute (modulus offset : CInputRef ctx (.unsignedWord width))
    (scratch : Scratch ctx width) (environment : (Model (oracles := oracles)
      (services := services)).Environment) (Reference : Register) {History : Type}
    [Fintype History] (state : State ctx Reference (services.HiddenState × History)) :
    (test modulus offset scratch).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := testRecord (oracles := oracles) (services := services)
          modulus offset scratch entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_sequenceStoreRecord
    (Native.leaf (model := Model (oracles := oracles) (services := services))
      (allowAllocation := false) (Comparison.clearOp modulus scratch.negative))
    (Native.leaf (model := Model (oracles := oracles) (services := services))
      (allowAllocation := false) (Comparison.zeroOp offset scratch.negative scratch.isZero))
    environment
    (Native.step (model := Model (oracles := oracles) (services := services))
      (allowAllocation := false) (Comparison.clearOp modulus scratch.negative))
    (Native.step (model := Model (oracles := oracles) (services := services))
      (allowAllocation := false) (Comparison.zeroOp offset scratch.negative scratch.isZero))
    (fun ref {_} _ part => Native.leaf_execute (model := Model (oracles := oracles)
      (services := services)) (allowAllocation := false)
      (Comparison.clearOp modulus scratch.negative) environment ref part)
    (fun ref {_} _ part => Native.leaf_execute (model := Model (oracles := oracles)
      (services := services)) (allowAllocation := false)
      (Comparison.zeroOp offset scratch.negative scratch.isZero) environment ref part)
    Reference state

/-- Exact chronological Store after the two native writes. -/
def testedStore (modulus offset : CInputRef ctx (.unsignedWord width))
    (scratch : Scratch ctx width) (store : Store ctx) : Store ctx :=
  (store.applyOp (Comparison.clearOp modulus scratch.negative)).applyOp
    (Comparison.zeroOp offset scratch.negative scratch.isZero)

lemma testRecord_store (modulus offset : CInputRef ctx (.unsignedWord width))
    (scratch : Scratch ctx width) (store : Store ctx) :
    (testRecord (oracles := oracles) (services := services) modulus offset scratch store).1 =
      testedStore modulus offset scratch store := rfl

/-- Every separately addressed read survives both real writes. -/
lemma testedStore_read {shape : CShape} (modulus offset : CInputRef ctx (.unsignedWord width))
    (scratch : Scratch ctx width) (source : CInputRef ctx shape)
    (wordSafe : scratch.negative.key ∉ source.storageKeys)
    (flagSafe : scratch.isZero.key ∉ source.storageKeys) (store : Store ctx) :
    (testedStore modulus offset scratch store).read source = store.read source := by
  rw [testedStore, Store.read_applyOp_of_not_mem_storageKeys _ _ _ flagSafe,
    Store.read_applyOp_of_not_mem_storageKeys _ _ _ wordSafe]

/-- The actual equality reads the original offset and the real zero just written. -/
lemma testedStore_flag (modulus offset : CInputRef ctx (.unsignedWord width))
    (scratch : Scratch ctx width) (sourceSafe : scratch.negative.key ∉ offset.storageKeys)
    (store : Store ctx) :
    (testedStore modulus offset scratch store).read scratch.zeroRead =
      .bit (decide (storedWord offset store = 0)) := by
  change ((Comparison.clearedStore modulus scratch.negative store).applyOp
    (Comparison.zeroOp offset scratch.negative scratch.isZero)).read
      (.storage (Comparison.zeroOp offset scratch.negative scratch.isZero).outputRef.toCStorageRef)
        = _
  rw [Store.read_applyOp_output]
  change CShape.Value.bit (decide
    (((Comparison.clearedStore modulus scratch.negative store).read offset).toNat =
      ((Comparison.clearedStore modulus scratch.negative store).read
        (Comparison.preparedRead scratch.negative)).toNat)) = _
  rw [Comparison.clearedStore_zero]
  have retained := Store.read_applyOp_of_not_mem_storageKeys store
    (Comparison.clearOp modulus scratch.negative) offset sourceSafe
  change (Comparison.clearedStore modulus scratch.negative store).read offset =
    store.read offset at retained
  rw [retained]
  cases actual : store.read offset with
  | unsignedWord value =>
      simp only [storedWord, actual]
      have equivalent : value.val = 0 ↔ BitVec.ofFin value = 0 :=
        BitVec.toNat_inj (x := BitVec.ofFin value) (y := BitVec.ofNat width 0)
      change CShape.Value.bit (decide (value.val = 0 % 2 ^ width)) =
        CShape.Value.bit (decide (BitVec.ofFin value = 0))
      rw [Nat.zero_mod]
      exact congrArg CShape.Value.bit
        (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using equivalent))

/-- One paid subtraction writes modulus minus offset into the real threshold cell. -/
def differenceOp (modulus offset : CInputRef ctx (.unsignedWord width))
    (scratch : Scratch ctx width) :
    ClassicalOp (.product (.unsignedWord width) (.unsignedWord width))
      (.unsignedWord width) ctx ctx :=
  .wordBinary .sub width ctx (.product modulus offset) scratch.threshold

/-- The mathematical threshold is read from the output of that actual instruction. -/
lemma differenceOp_word (modulus offset : CInputRef ctx (.unsignedWord width))
    (scratch : Scratch ctx width) (store : Store ctx) :
    storedWord scratch.thresholdRead (store.applyOp (differenceOp modulus offset scratch)) =
      storedWord modulus store - storedWord offset store := by
  have actual : (store.applyOp (differenceOp modulus offset scratch)).read scratch.thresholdRead =
      CShape.wordSub width (store.read modulus) (store.read offset) :=
    Store.read_applyOp_output store (differenceOp modulus offset scratch)
  unfold storedWord
  rw [actual]
  cases store.read modulus with
  | unsignedWord left =>
      cases store.read offset with
      | unsignedWord right =>
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub]
          change (left.val + 2 ^ width - right.val) % 2 ^ width =
            (2 ^ width - right.val + left.val) % 2 ^ width
          congr 1
          have bounded := right.isLt
          omega

/-- Both actually executed leaves and their sequence node occur in the stored syntax. -/
lemma test_size (modulus offset : CInputRef ctx (.unsignedWord width))
    (scratch : Scratch ctx width) :
    (test (oracles := oracles) (services := services) modulus offset scratch).size = 3 := rfl

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
