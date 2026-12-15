/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Calibration
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Fraction
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Induction
import all QuantumAlg.Components.Classical.NumberTheory.Nat.Sub.Correctness

/-!
# Initialization of the actual powers and retry latch

The denominator and numerator arrive in the same Store produced by the real
prime scan. The native subtraction, significant-bit loads and Boolean
operation overwrite the remaining cells before the first comparison.
-/

namespace QuantumAlg.FiniteCyclicDLP.Binary.RetryController

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width phaseWidth : Nat}

private def powersStartRecord (frame : Frame ctx width phaseWidth) :
    Store ctx → Store ctx × (powersStart (model := model) frame).Path :=
  let miss := binaryOp .sub frame.denominator frame.numerator frame.miss
  let three := load (model := model) frame.three 3
  let missPower := load (model := model) frame.missPower 1
  let denominatorPower := load (model := model) frame.denominatorPower 1
  let count := load (model := model) frame.count 0
  let latch := BitWord.instruction (execution := model) (setRunningOp frame)
  Circuit.sequenceStoreRecord (BitWord.instruction miss)
    (three.seq (missPower.seq (denominatorPower.seq (count.seq latch))))
    (BitWord.instructionStep miss)
    (Circuit.sequenceStoreRecord three (missPower.seq (denominatorPower.seq (count.seq latch)))
      (loadRecord frame.three 3)
      (Circuit.sequenceStoreRecord missPower (denominatorPower.seq (count.seq latch))
        (loadRecord frame.missPower 1)
        (Circuit.sequenceStoreRecord denominatorPower (count.seq latch)
          (loadRecord frame.denominatorPower 1)
          (Circuit.sequenceStoreRecord count latch (loadRecord frame.count 0)
            (BitWord.instructionStep (setRunningOp frame))))))

private lemma powersStart_execute (frame : Frame ctx width phaseWidth)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (powersStart (model := model) frame).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := powersStartRecord (model := model) frame entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  apply Circuit.execute_sequenceStoreRecord
  · intro reference history _ input
    exact BitWord.bitWord_instruction_execute _ environment input
  · intro reference history _ input
    apply Circuit.execute_sequenceStoreRecord
    · intro reference history _ input
      exact load_execute frame.three 3 environment reference input
    · intro reference history _ input
      apply Circuit.execute_sequenceStoreRecord
      · intro reference history _ input
        exact load_execute frame.missPower 1 environment reference input
      · intro reference history _ input
        apply Circuit.execute_sequenceStoreRecord
        · intro reference history _ input
          exact load_execute frame.denominatorPower 1 environment reference input
        · intro reference history _ input
          apply Circuit.execute_sequenceStoreRecord
          · intro reference history _ input
            exact load_execute frame.count 0 environment reference input
          · intro reference history _ input
            exact BitWord.bitWord_instruction_execute _ environment input

private lemma load_separate {bits : Nat} (out : CWriteRef ctx (.unsignedWord bits))
    (constant : Nat) (store : Store ctx) {shape : CShape} (other : CWriteRef ctx shape)
    (apart : out.key ≠ other.key) :
    (loadRecord (model := model) out constant store).1.read (read other) =
      store.read (read other) :=
  loadRecord_read_other out constant store _
      (by simpa only [read, CInputRef.storageKeys, List.mem_singleton] using apart)

private lemma wordBitGet_of_zero {bits : Nat} (value : CShape.Value (.unsignedWord bits))
    (index : Fin bits) (zero : value.toNat = 0) : value.wordBitGet index = .bit false := by
  cases value with
  | unsignedWord word =>
      change word.val = 0 at zero
      simp only [CShape.Value.wordBitGet, zero, Nat.zero_testBit]

omit [BitWord.Selected model] in
private lemma running_from_zero (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (zero : (store.read (read frame.zero)).toNat = 0) :
    ((store.applyOp (setRunningOp frame)).read (read frame.running)).toBool = true := by
  change ((store.applyOp (setRunningOp frame)).read
    (.storage (setRunningOp frame).outputRef.toCStorageRef)).toBool = _
  rw [Store.read_applyOp_output]
  unfold setRunningOp
  rw [ClassicalOp.eval_bit]
  let value := store.read (read frame.zero)
  let first : Fin (powerBits width phaseWidth) := ⟨0, by unfold powerBits; omega⟩
  change (Resource.BitOpcode.not.eval (value.wordBitGet first)).toBool = true
  rw [wordBitGet_of_zero value first zero]
  rfl

/-- Actual initialization produces exactly the index-zero representation. -/
lemma powersStartRecord_correct (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (distinct : frame.keys.Nodup) {numerator denominator : Nat}
    (numRead : (store.read (read frame.numerator)).toNat = numerator)
    (denRead : (store.read (read frame.denominator)).toNat = denominator)
    (zero : (store.read (read frame.zero)).toNat = 0) (ordered : numerator ≤ denominator) :
    PowersAt frame (powersStartRecord (model := model) frame store).1
      numerator denominator 0 true := by
  let sub := binaryOp .sub frame.denominator frame.numerator frame.miss
  let missed := store.applyOp sub
  let literal := (loadRecord (model := model) frame.three 3 missed).1
  let first := (loadRecord (model := model) frame.missPower 1 literal).1
  let second := (loadRecord (model := model) frame.denominatorPower 1 first).1
  let cursor := (loadRecord (model := model) frame.count 0 second).1
  let latch := setRunningOp frame
  let result := cursor.applyOp latch
  have apart (i j : Fin 12) (different : i ≠ j) :
      frame.keys.get i ≠ frame.keys.get j := distinctKeys distinct i j different
  have threeFits : 3 < 2 ^ powerBits width phaseWidth := by
    have two : 2 ≤ powerBits width phaseWidth := by unfold powerBits; omega
    exact (by decide : 3 < 2 ^ (2 : Nat)).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two two)
  have oneFits : 1 < 2 ^ powerBits width phaseWidth := (by decide : 1 < 3).trans threeFits
  have missValue : (missed.read (read frame.miss)).toNat = denominator - numerator := by
    change ((store.applyOp sub).read (.storage sub.outputRef.toCStorageRef)).toNat = _
    rw [Store.read_applyOp_output]
    change (CShape.wordSub _ (store.read (read frame.denominator))
      (store.read (read frame.numerator))).toNat = _
    rw [ClassicalRoutines.NumberTheory.NatSub.wordSub_toNat_eq_sub _ _
      (by rw [numRead, denRead]; exact ordered), denRead, numRead]
  change PowersAt frame result numerator denominator 0 true
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [read_other cursor latch frame.three (apart ⟨10, by decide⟩ ⟨6, by decide⟩ (by decide)),
      load_separate frame.count 0 second frame.three (apart ⟨11, by decide⟩ ⟨6, by decide⟩
        (by decide)),
      load_separate frame.denominatorPower 1 first frame.three (apart ⟨9, by decide⟩
        ⟨6, by decide⟩ (by decide)),
      load_separate frame.missPower 1 literal frame.three (apart ⟨8, by decide⟩ ⟨6, by decide⟩
        (by decide)), loadRecord_read, Nat.mod_eq_of_lt threeFits]
  · rw [read_other cursor latch frame.miss (apart ⟨10, by decide⟩ ⟨7, by decide⟩ (by decide)),
      load_separate frame.count 0 second frame.miss (apart ⟨11, by decide⟩ ⟨7, by decide⟩
        (by decide)),
      load_separate frame.denominatorPower 1 first frame.miss (apart ⟨9, by decide⟩
        ⟨7, by decide⟩ (by decide)),
      load_separate frame.missPower 1 literal frame.miss (apart ⟨8, by decide⟩ ⟨7, by decide⟩
        (by decide)),
      load_separate frame.three 3 missed frame.miss (apart ⟨6, by decide⟩ ⟨7, by decide⟩
        (by decide)), missValue]
  · rw [read_other cursor latch frame.denominator (apart ⟨10, by decide⟩ ⟨2, by decide⟩
        (by decide)),
      load_separate frame.count 0 second frame.denominator (apart ⟨11, by decide⟩ ⟨2, by decide⟩
        (by decide)),
      load_separate frame.denominatorPower 1 first frame.denominator (apart ⟨9, by decide⟩
        ⟨2, by decide⟩ (by decide)),
      load_separate frame.missPower 1 literal frame.denominator (apart ⟨8, by decide⟩ ⟨2, by decide⟩
        (by decide)),
      load_separate frame.three 3 missed frame.denominator (apart ⟨6, by decide⟩ ⟨2, by decide⟩
        (by decide)),
      read_other store sub frame.denominator (apart ⟨7, by decide⟩ ⟨2, by decide⟩ (by decide)),
      denRead]
  · rw [read_other cursor latch frame.missPower (apart ⟨10, by decide⟩ ⟨8, by decide⟩ (by decide)),
      load_separate frame.count 0 second frame.missPower (apart ⟨11, by decide⟩ ⟨8, by decide⟩
        (by decide)),
      load_separate frame.denominatorPower 1 first frame.missPower (apart ⟨9, by decide⟩
        ⟨8, by decide⟩ (by decide)),
      loadRecord_read, Nat.mod_eq_of_lt oneFits, pow_zero]
  · rw [read_other cursor latch frame.denominatorPower (apart ⟨10, by decide⟩ ⟨9, by decide⟩
        (by decide)),
      load_separate frame.count 0 second frame.denominatorPower (apart ⟨11, by decide⟩
        ⟨9, by decide⟩ (by decide)),
      loadRecord_read, Nat.mod_eq_of_lt oneFits, pow_zero]
  · rw [read_other cursor latch frame.count (apart ⟨10, by decide⟩ ⟨11, by decide⟩ (by decide)),
      loadRecord_read, Nat.zero_mod]
  · apply running_from_zero frame cursor
    rw [load_separate frame.count 0 second frame.zero (apart ⟨11, by decide⟩ ⟨5, by decide⟩
        (by decide)),
      load_separate frame.denominatorPower 1 first frame.zero (apart ⟨9, by decide⟩
        ⟨5, by decide⟩ (by decide)),
      load_separate frame.missPower 1 literal frame.zero (apart ⟨8, by decide⟩ ⟨5, by decide⟩
        (by decide)),
      load_separate frame.three 3 missed frame.zero (apart ⟨6, by decide⟩ ⟨5, by decide⟩
        (by decide)),
      read_other store sub frame.zero (apart ⟨7, by decide⟩ ⟨5, by decide⟩ (by decide)), zero]

/-- Complete record of the same fraction setup, initializer and bounded loop. -/
def intoRecord (order : CInputRef ctx (.unsignedWord (width + 1)))
    (frame : Frame ctx width phaseWidth) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (into (model := model) order frame).Path :=
  let loop := Circuit.iterate (retryCapacity width) (retryRound (model := model) frame)
  Circuit.sequenceRecord (fraction order frame) ((powersStart frame).seq loop)
    (Circuit.preserveHiddenRecord (fractionRecord order frame))
    (Circuit.sequenceRecord (powersStart frame) loop
      (Circuit.preserveHiddenRecord (powersStartRecord frame))
      (retryLoopRecord frame (retryCapacity width)))

/-- The existing interpreter yields precisely the complete paid controller record. -/
lemma into_execute (order : CInputRef ctx (.unsignedWord (width + 1)))
    (frame : Frame ctx width phaseWidth) (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (into (model := model) order frame).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := intoRecord (model := model) order frame (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  apply Circuit.execute_sequenceRecord
  · intro reference history _ input
    exact fraction_execute order frame environment reference input
  · intro reference history _ input
    apply Circuit.execute_sequenceRecord
    · intro reference history _ input
      exact powersStart_execute frame environment reference input
    · intro reference history _ input
      exact retryLoop_execute frame environment reference input _

/-- The actual controller's count is determined by the real fraction outputs. -/
lemma intoRecord_count_of_fraction (order : CInputRef ctx (.unsignedWord (width + 1)))
    (frame : Frame ctx width phaseWidth) (store : Store ctx) (service : model.HiddenState)
    (distinct : frame.keys.Nodup) {numerator denominator : Nat}
    (numRead : ((fractionRecord (model := model) order frame store).1.read
      (read frame.numerator)).toNat = numerator)
    (denRead : ((fractionRecord (model := model) order frame store).1.read
      (read frame.denominator)).toNat = denominator)
    (zero : ((fractionRecord (model := model) order frame store).1.read
      (read frame.zero)).toNat = 0)
    (ordered : numerator ≤ denominator)
    (fits : denominator < 2 ^ baseBits width phaseWidth)
    (last : retryPasses numerator denominator (retryCapacity width)) :
    let result := intoRecord (model := model) order frame (store, service)
    (result.1.1.read (read frame.count)).toNat =
      integerRetryCount numerator denominator (retryCapacity width) ∧
      result.1.2 = service := by
  let computed := (fractionRecord (model := model) order frame store).1
  let start := (powersStartRecord (model := model) frame computed).1
  have initial := powersStartRecord_correct frame computed distinct numRead denRead zero ordered
  exact retryLoopRecord_count frame start service distinct initial fits last

/-- The same real controller uses the actual stored order to write the
least passing count for the existing known-order binary experiment. -/
lemma intoRecord_knownOrder_count {G : Type*} [Group G] (P : KnownOrderProblem G)
    (nontrivial : P.order ≠ 1) (order : CInputRef ctx (.unsignedWord (groupWidth P + 1)))
    (frame : Frame ctx (groupWidth P) (OrderPreparation.width P))
    (store : Store ctx) (input : (store.read order).toNat = P.order) (service : model.HiddenState)
    (distinct : frame.keys.Nodup) :
    let result := intoRecord (model := model) order frame (store, service)
    (result.1.1.read (read frame.count)).toNat =
      cappedRetryCount P.order (groupWidth P) (OrderPreparation.width P) ∧
      result.1.2 = service := by
  have orderFits : P.order ≤ 2 ^ groupWidth P := Nat.le_pow_clog Nat.one_lt_two _
  have phaseFits : P.order ≤ 2 ^ OrderPreparation.width P := order_le_fourierModulus P
  have represented := fractionRecord_values order frame store distinct input P.order_pos
    orderFits phaseFits
  exact intoRecord_count_of_fraction order frame store service distinct represented.numeratorValue
    represented.denominatorValue represented.zeroValue (cappedRetryNumerator_le_denominator P)
    (denominator_fits P.order_pos orderFits) (cappedRetryCapacity_passes P nontrivial)

end

end QuantumAlg.FiniteCyclicDLP.Binary.RetryController
