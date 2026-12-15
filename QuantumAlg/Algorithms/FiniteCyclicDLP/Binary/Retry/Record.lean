/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Controller
import all QuantumAlg.Components.Classical.ConstantWord.Semantics
import all QuantumAlg.Core.Algorithm.ClassicalOp
import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record
import all QuantumAlg.Core.Execution.Classical.Iteration
import all QuantumAlg.Core.Execution.Store
import all QuantumAlg.Core.Execution.Store.Read
import Mathlib.Data.List.Nodup

/-!
# Full execution records of the retry comparator

The actual less-than output controls the increment. In the idle arm the
entire store and service state remain fixed. The execution equations retain
every incoming reference and history block.
-/

namespace QuantumAlg.FiniteCyclicDLP.Binary.RetryController

open Execution ClassicalRoutines
open ClassicalAlgorithms.TerminalDecode

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width phaseWidth : Nat}

private def idRecord (store : Store ctx) :
    Store ctx × (Circuit.id (model := model) (allowAllocation := true) ctx).Path := (store, ())

private def loadRecord {bits : Nat} (out : CWriteRef ctx (.unsignedWord bits))
    (value : Nat) : Store ctx → Store ctx × (load (model := model) out value).Path :=
  Circuit.sequenceStoreRecord (binary .bitXor out out out)
    (ConstantWord.fold out (List.ofFn (ConstantWord.constantBits value.size value)))
    (BitWord.instructionStep (binaryOp .bitXor out out out))
    (ConstantWord.foldStep out (List.ofFn (ConstantWord.constantBits value.size value)))

private lemma load_execute {bits : Nat} (out : CWriteRef ctx (.unsignedWord bits))
    (value : Nat) (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (load (model := model) out value).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := loadRecord (model := model) out value entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  apply Circuit.execute_sequenceStoreRecord
  · intro reference history _ input
    exact BitWord.bitWord_instruction_execute _ environment input
  · intro reference history _ input
    exact ConstantWord.constantWord_fold_execute out _ reference input

private lemma loadRecord_read {bits : Nat} (out : CWriteRef ctx (.unsignedWord bits))
    (value : Nat) (store : Store ctx) :
    ((loadRecord (model := model) out value store).1.read (read out)).toNat =
      value % 2 ^ bits := by
  change ((ConstantWord.foldStep (model := model) out
    (List.ofFn (ConstantWord.constantBits value.size value))
    (store.applyOp (binaryOp .bitXor out out out))).1.read
      (ConstantWord.targetRead out)).toNat = _
  rw [ConstantWord.constantWord_fold_read]
  have cleared := Store.read_applyOp_output store (binaryOp .bitXor out out out)
  have clear :
      (((store.applyOp (binaryOp .bitXor out out out)).read
        (ConstantWord.targetRead out)).toNat) = 0 := by
    change (store.applyOp (binaryOp .bitXor out out out)).read (read out) =
      CShape.wordBitXor bits (store.read (read out)) (store.read (read out)) at cleared
    change (((store.applyOp (binaryOp .bitXor out out out)).read (read out)).toNat) = 0
    rw [cleared]
    simp [CShape.wordBitXor, CShape.wordOfNat_val]
  have wrapping := terminalAccumulator_mod (2 ^ bits)
    (List.ofFn (ConstantWord.constantBits value.size value)) 0
  rw [Nat.zero_mod] at wrapping
  rw [clear, wrapping, terminalAccumulator_ofFn,
    accumulatorFold_zero_eq_bigEndianFold, bigEndianFold_eq_ofBits]
  have inputBits : (ConstantWord.constantBits value.size value ∘ Fin.rev) =
      fun index : Fin value.size => value.testBit index.val := by
    funext index
    simp only [Function.comp_apply, ConstantWord.constantBits, Fin.rev_rev]
  rw [inputBits, Nat.ofBits_testBit, Nat.mod_eq_of_lt (Nat.size_le.mp le_rfl)]

private lemma loadRecord_read_other {bits : Nat} (out : CWriteRef ctx (.unsignedWord bits))
    (value : Nat) (store : Store ctx) {shape : CShape} (other : CInputRef ctx shape)
    (separate : out.key ∉ other.storageKeys) :
    (loadRecord (model := model) out value store).1.read other = store.read other := by
  let clear := binaryOp .bitXor out out out
  change (ConstantWord.foldStep (model := model) out
    (List.ofFn (ConstantWord.constantBits value.size value))
      (store.applyOp clear)).1.read other = _
  rw [ConstantWord.constantWord_fold_read_other out _ other separate]
  exact Store.read_applyOp_of_not_mem_storageKeys store clear other separate

private def advanceRecord (frame : Frame ctx width phaseWidth) :
    Store ctx → Store ctx × (advance (model := model) frame).Path :=
  Circuit.sequenceStoreRecord
    (binary .mulLow frame.missPower frame.miss frame.missPower)
    ((binary .mulLow frame.denominatorPower frame.denominator frame.denominatorPower).seq
      (unary .increment frame.count))
    (BitWord.instructionStep (binaryOp .mulLow frame.missPower frame.miss frame.missPower))
    (Circuit.sequenceStoreRecord
      (binary .mulLow frame.denominatorPower frame.denominator frame.denominatorPower)
      (unary .increment frame.count)
      (BitWord.instructionStep
        (binaryOp .mulLow frame.denominatorPower frame.denominator frame.denominatorPower))
      (BitWord.instructionStep (unaryOp .increment frame.count)))

private lemma advance_execute (frame : Frame ctx width phaseWidth)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (advance (model := model) frame).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := advanceRecord (model := model) frame entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  apply Circuit.execute_sequenceStoreRecord
  · intro reference history _ input
    exact BitWord.bitWord_instruction_execute _ environment input
  · intro reference history _ input
    apply Circuit.execute_sequenceStoreRecord
    · intro reference history _ input
      exact BitWord.bitWord_instruction_execute _ environment input
    · intro reference history _ input
      exact BitWord.bitWord_instruction_execute _ environment input

private def compareRecord (frame : Frame ctx width phaseWidth) :
    Store ctx → Store ctx × (compare (model := model) frame).Path :=
  Circuit.sequenceStoreRecord
    (binary .mulLow frame.three frame.missPower frame.scratch)
    ((binary .lessThan frame.denominatorPower frame.scratch frame.running).seq
      (.ifBit (read frame.running) (advance frame) (.id ctx)))
    (BitWord.instructionStep (binaryOp .mulLow frame.three frame.missPower frame.scratch))
    (Circuit.sequenceStoreRecord
      (binary .lessThan frame.denominatorPower frame.scratch frame.running)
      (.ifBit (read frame.running) (advance frame) (.id ctx))
      (BitWord.instructionStep
        (binaryOp .lessThan frame.denominatorPower frame.scratch frame.running))
      (Circuit.ifBitStoreRecord (read frame.running) (advance frame) (.id ctx)
        (advanceRecord frame) idRecord))

/-- Actual fixed-path store transition for one bounded retry round. -/
def retryRoundRecord (frame : Frame ctx width phaseWidth) :
    Store ctx → Store ctx × (retryRound (model := model) frame).Path :=
  Circuit.ifBitStoreRecord (read frame.running) (compare frame) (.id ctx)
    (compareRecord frame) idRecord

omit [BitWord.Selected model] in
private lemma mulLow_read {bits : Nat} (store : Store ctx)
    (left right out : CWriteRef ctx (.unsignedWord bits)) :
    ((store.applyOp (binaryOp .mulLow left right out)).read (read out)).toNat =
      ((store.read (read left)).toNat * (store.read (read right)).toNat) % 2 ^ bits := by
  change ((store.applyOp (binaryOp .mulLow left right out)).read
    (.storage (binaryOp .mulLow left right out).outputRef.toCStorageRef)).toNat = _
  rw [Store.read_applyOp_output]
  rfl

omit [BitWord.Selected model] in
private lemma lessThan_read {bits : Nat} (store : Store ctx)
    (left right : CWriteRef ctx (.unsignedWord bits)) (out : CWriteRef ctx .bit) :
    ((store.applyOp (binaryOp .lessThan left right out)).read (read out)).toBool =
      decide ((store.read (read left)).toNat < (store.read (read right)).toNat) := by
  change ((store.applyOp (binaryOp .lessThan left right out)).read
    (.storage (binaryOp .lessThan left right out).outputRef.toCStorageRef)).toBool = _
  rw [Store.read_applyOp_output]
  rfl

omit [BitWord.Selected model] in
private lemma increment_read {bits : Nat} (store : Store ctx)
    (out : CWriteRef ctx (.unsignedWord bits)) :
    ((store.applyOp (unaryOp .increment out)).read (read out)).toNat =
      ((store.read (read out)).toNat + 1) % 2 ^ bits := by
  change ((store.applyOp (unaryOp .increment out)).read
    (.storage (unaryOp .increment out).outputRef.toCStorageRef)).toNat = _
  rw [Store.read_applyOp_output]
  rfl

omit [BitWord.Selected model] in
private lemma read_other {input output observed : CShape} (store : Store ctx)
    (op : ClassicalOp input output ctx ctx) (other : CWriteRef ctx observed)
    (separate : op.outputRef.key ≠ other.key) :
    (store.applyOp op).read (read other) = store.read (read other) :=
  Store.read_applyOp_of_not_mem_storageKeys store op (read other)
    (by simpa only [read, CInputRef.storageKeys, List.mem_singleton] using separate)

omit [BitWord.Selected model] in
private lemma distinctKeys {frame : Frame ctx width phaseWidth} (distinct : frame.keys.Nodup)
    (first second : Fin 12) (different : first ≠ second) :
    frame.keys.get first ≠ frame.keys.get second :=
  fun same => different (distinct.injective_get same)

private lemma advanceRecord_read_other (frame : Frame ctx width phaseWidth) (store : Store ctx)
    {shape : CShape} (other : CWriteRef ctx shape)
    (missApart : frame.missPower.key ≠ other.key)
    (denominatorApart : frame.denominatorPower.key ≠ other.key)
    (countApart : frame.count.key ≠ other.key) :
    ((advanceRecord (model := model) frame store).1).read (read other) =
      store.read (read other) := by
  let missOp := binaryOp .mulLow frame.missPower frame.miss frame.missPower
  let denominatorOp := binaryOp .mulLow frame.denominatorPower frame.denominator
    frame.denominatorPower
  let countOp := unaryOp .increment frame.count
  let withMiss := store.applyOp missOp
  let withDenominator := withMiss.applyOp denominatorOp
  change (withDenominator.applyOp countOp).read (read other) = _
  rw [read_other withDenominator countOp other countApart,
    read_other withMiss denominatorOp other denominatorApart,
    read_other store missOp other missApart]

/-- The actual three native updates write exactly the two products and the
next cursor whenever all three arithmetic results fit. -/
lemma advanceRecord_reads (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (distinct : frame.keys.Nodup)
    (missFits : (store.read (read frame.missPower)).toNat *
      (store.read (read frame.miss)).toNat < 2 ^ powerBits width phaseWidth)
    (denominatorFits : (store.read (read frame.denominatorPower)).toNat *
      (store.read (read frame.denominator)).toNat < 2 ^ powerBits width phaseWidth)
    (countFits : (store.read (read frame.count)).toNat + 1 < 2 ^ countBits width) :
    let after := (advanceRecord (model := model) frame store).1
    (after.read (read frame.missPower)).toNat =
      (store.read (read frame.missPower)).toNat * (store.read (read frame.miss)).toNat ∧
    (after.read (read frame.denominatorPower)).toNat =
      (store.read (read frame.denominatorPower)).toNat *
        (store.read (read frame.denominator)).toNat ∧
    (after.read (read frame.count)).toNat = (store.read (read frame.count)).toNat + 1 := by
  let missOp := binaryOp .mulLow frame.missPower frame.miss frame.missPower
  let denominatorOp := binaryOp .mulLow frame.denominatorPower frame.denominator
    frame.denominatorPower
  let nextOp := unaryOp .increment frame.count
  let withMiss := store.applyOp missOp
  let withDenominator := withMiss.applyOp denominatorOp
  let after := withDenominator.applyOp nextOp
  have separate (i j : Fin 12) (different : i ≠ j) :
      frame.keys.get i ≠ frame.keys.get j := distinctKeys distinct i j different
  change (after.read (read frame.missPower)).toNat = _ ∧
    (after.read (read frame.denominatorPower)).toNat = _ ∧
    (after.read (read frame.count)).toNat = _
  constructor
  · rw [read_other withDenominator nextOp frame.missPower
      (separate 11 8 (by decide)),
      read_other withMiss denominatorOp frame.missPower
        (separate 9 8 (by decide))]
    change ((store.applyOp missOp).read (read frame.missPower)).toNat = _
    rw [mulLow_read, Nat.mod_eq_of_lt missFits]
  · constructor
    · rw [read_other withDenominator nextOp frame.denominatorPower
        (separate 11 9 (by decide))]
      change ((withMiss.applyOp denominatorOp).read (read frame.denominatorPower)).toNat = _
      rw [mulLow_read,
        read_other store missOp frame.denominatorPower
          (separate 8 9 (by decide)),
        read_other store missOp frame.denominator
          (separate 8 2 (by decide)),
        Nat.mod_eq_of_lt denominatorFits]
    · change ((withDenominator.applyOp nextOp).read (read frame.count)).toNat = _
      rw [increment_read, read_other withMiss denominatorOp frame.count
        (separate 9 11 (by decide)),
        read_other store missOp frame.count
          (separate 8 11 (by decide)), Nat.mod_eq_of_lt countFits]

private def comparisonStore (frame : Frame ctx width phaseWidth) (store : Store ctx) : Store ctx :=
  let scale := binaryOp .mulLow frame.three frame.missPower frame.scratch
  let test := binaryOp .lessThan frame.denominatorPower frame.scratch frame.running
  (store.applyOp scale).applyOp test

omit [BitWord.Selected model] in
private lemma comparisonStore_read_other (frame : Frame ctx width phaseWidth) (store : Store ctx)
    {shape : CShape} (other : CWriteRef ctx shape)
    (scratchApart : frame.scratch.key ≠ other.key)
    (runningApart : frame.running.key ≠ other.key) :
    (comparisonStore frame store).read (read other) = store.read (read other) := by
  let scale := binaryOp .mulLow frame.three frame.missPower frame.scratch
  let test := binaryOp .lessThan frame.denominatorPower frame.scratch frame.running
  unfold comparisonStore
  rw [read_other (store.applyOp scale) test other runningApart,
    read_other store scale other scratchApart]

private lemma retryRoundRecord_active_store (frame : Frame ctx width phaseWidth)
    (store : Store ctx) (active : (store.read (read frame.running)).toBool = true) :
    let tested := comparisonStore frame store
    (retryRoundRecord (model := model) frame store).1 =
      if (tested.read (read frame.running)).toBool then
        (advanceRecord (model := model) frame tested).1 else tested := by
  intro tested
  have outer := Circuit.ifBitStoreRecord_store (read frame.running)
    (compare (model := model) frame) (.id ctx) (compareRecord frame) idRecord store
  have entered : (retryRoundRecord (model := model) frame store).1 =
      (compareRecord (model := model) frame store).1 := outer.trans (ite_eq_left active)
  refine entered.trans ?_
  exact Circuit.ifBitStoreRecord_store (read frame.running)
    (advance (model := model) frame) (.id ctx) (advanceRecord frame) idRecord tested

omit [BitWord.Selected model] in
/-- The next real running bit encodes failure of the exact integer
comparison whenever the scaled operand fits. -/
lemma scaledComparison_bool (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (separate : frame.scratch.key ≠ frame.denominatorPower.key)
    (fits : (store.read (read frame.three)).toNat *
      (store.read (read frame.missPower)).toNat < 2 ^ powerBits width phaseWidth) :
    ((comparisonStore frame store).read (read frame.running)).toBool =
      decide ((store.read (read frame.denominatorPower)).toNat <
        (store.read (read frame.three)).toNat * (store.read (read frame.missPower)).toNat) := by
  unfold comparisonStore
  have denominator := read_other store
    (binaryOp .mulLow frame.three frame.missPower frame.scratch)
    frame.denominatorPower separate
  rw [lessThan_read, denominator, mulLow_read, Nat.mod_eq_of_lt fits]

/-- A passing comparison writes the latch and leaves the existing count as
the returned cursor, provided the cursor uses a different actual cell. -/
lemma retryRoundRecord_pass (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (active : (store.read (read frame.running)).toBool = true)
    (separatePower : frame.scratch.key ≠ frame.denominatorPower.key)
    (separateScratch : frame.scratch.key ≠ frame.count.key)
    (separateRunning : frame.running.key ≠ frame.count.key)
    (fits : (store.read (read frame.three)).toNat *
      (store.read (read frame.missPower)).toNat < 2 ^ powerBits width phaseWidth)
    (passes : (store.read (read frame.three)).toNat * (store.read (read frame.missPower)).toNat ≤
      (store.read (read frame.denominatorPower)).toNat) :
    let result := (retryRoundRecord (model := model) frame store).1
    (result.read (read frame.running)).toBool = false ∧
      result.read (read frame.count) = store.read (read frame.count) := by
  let tested := comparisonStore frame store
  have rejected : (tested.read (read frame.running)).toBool = false := by
    simpa only [tested, Nat.not_lt.mpr passes, decide_false] using
      scaledComparison_bool frame store separatePower fits
  have stopped : (retryRoundRecord (model := model) frame store).1 = tested := by
    rw [retryRoundRecord_active_store frame store active]
    change (if (tested.read (read frame.running)).toBool then _ else tested) = tested
    simp [rejected]
  dsimp only
  rw [stopped]
  exact ⟨rejected, comparisonStore_read_other frame store
    frame.count separateScratch separateRunning⟩

omit [BitWord.Selected model] in
private lemma id_execute (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (Circuit.id (model := model) ctx).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := idRecord (model := model) entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) :=
  (Circuit.execute_id_mapClassical (environment := environment) Reference state).trans
    (ExecutionState.executionState_mapClassical_congr _ rfl)

private lemma comparison_execute (frame : Frame ctx width phaseWidth)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (compare (model := model) frame).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := compareRecord (model := model) frame entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  apply Circuit.execute_sequenceStoreRecord
  · intro reference history _ input
    exact BitWord.bitWord_instruction_execute _ environment input
  · intro reference history _ input
    apply Circuit.execute_sequenceStoreRecord
    · intro reference history _ input
      exact BitWord.bitWord_instruction_execute _ environment input
    · intro reference history _ input
      exact Circuit.execute_ifBitStoreRecord _ _ _ environment (advanceRecord frame) idRecord
        (advance_execute frame environment) (id_execute environment) reference input

/-- The real next comparator and its selected branch act on each Store block. -/
lemma retryRound_execute (frame : Frame ctx width phaseWidth)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (retryRound (model := model) frame).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := retryRoundRecord (model := model) frame entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) :=
  Circuit.execute_ifBitStoreRecord _ _ _ environment (compareRecord frame) idRecord
    (comparison_execute frame environment) (id_execute environment) Reference state

/-- The caller-store transition lifted through the existing persistent service. -/
def retryRoundServiceRecord (frame : Frame ctx width phaseWidth) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (retryRound (model := model) frame).Path :=
  Circuit.preserveHiddenRecord (retryRoundRecord frame)

/-- Complete store, service state, and finite path of the actual bounded loop. -/
def retryLoopRecord (frame : Frame ctx width phaseWidth) (capacity : Nat)
    (input : Store ctx × model.HiddenState) :
    (Store ctx × model.HiddenState) ×
      (Circuit.iterate capacity (retryRound (model := model) frame)).Path :=
  let step := retryRoundServiceRecord (model := model) frame
  let next := (fun before => (step before).1)
  (next^[capacity] input, fun index : Fin capacity => (step (next^[index.val] input)).2)

/-- The real bounded loop records the actual input to every comparator and
keeps all joint quantum-reference and old path blocks. -/
lemma retryLoop_execute (frame : Frame ctx width phaseWidth)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History))
    (capacity : Nat) :
    (Circuit.iterate capacity (retryRound (model := model) frame)).execute
      environment Reference state = state.mapClassical (fun entry =>
        let result := retryLoopRecord (model := model) frame capacity (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  have actual := Circuit.execute_iterate_mapClassical (environment := environment)
    (retryRound (model := model) frame) (retryRoundServiceRecord frame)
    (fun reference _ _ current =>
      (retryRound_execute frame environment reference current).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl))
    capacity Reference state
  exact actual.trans (ExecutionState.executionState_mapClassical_congr _ rfl)

/-- A latched path returns exactly the incoming store with the identity path. -/
lemma retryRoundRecord_idle (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (idle : (store.read (read frame.running)).toBool = false) :
    retryRoundRecord (model := model) frame store = (store, Sum.inr ()) := by
  simp [retryRoundRecord, Circuit.ifBitStoreRecord, idle, idRecord]
  rfl

/-- An idle iteration consumes no native event at all. -/
lemma retryRoundRecord_idle_trace (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (idle : (store.read (read frame.running)).toBool = false) :
    (retryRound (model := model) frame).eventTrace
      (retryRoundRecord (model := model) frame store).2 = [] := by
  rw [retryRoundRecord_idle frame store idle]
  rfl

end

end QuantumAlg.FiniteCyclicDLP.Binary.RetryController
