/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Record
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Widths
import all QuantumAlg.Components.Classical.Model.BitWord.Iteration

/-!
# Least passing count in the actual retry loop

At iteration index (i), the actual counter contains the smaller of (i)
and the least passing index. At the first passing index the actual compare
clears the running bit. All later paths are identities.
-/

namespace QuantumAlg.FiniteCyclicDLP.Binary.RetryController

open Execution

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width phaseWidth : Nat}

/-- The stored powers and operands at one exact position of the integer scan. -/
structure PowersAt (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (numerator denominator index : Nat) (live : Bool) : Prop where
  three : (store.read (read frame.three)).toNat = 3
  miss : (store.read (read frame.miss)).toNat = denominator - numerator
  denominatorValue : (store.read (read frame.denominator)).toNat = denominator
  missPower : (store.read (read frame.missPower)).toNat = (denominator - numerator) ^ index
  denominatorPower : (store.read (read frame.denominatorPower)).toNat = denominator ^ index
  count : (store.read (read frame.count)).toNat = index
  running : (store.read (read frame.running)).toBool = live

private lemma bound_power {denominator base index : Nat} (leDenominator : base ≤ denominator)
    (fits : denominator < 2 ^ baseBits width phaseWidth)
    (within : index ≤ retryCapacity width) :
    base ^ index < 2 ^ powerBits width phaseWidth :=
  ((Nat.pow_le_pow_left leDenominator index).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))).trans_lt (retryPower_fits fits within)

omit [BitWord.Selected model] in
private lemma compared_at (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (distinct : frame.keys.Nodup) {numerator denominator index : Nat}
    (atIndex : PowersAt frame store numerator denominator index true)
    (fits : denominator < 2 ^ baseBits width phaseWidth) (within : index ≤ retryCapacity width) :
    PowersAt frame (comparisonStore frame store) numerator denominator index
      (decide (denominator ^ index < 3 * (denominator - numerator) ^ index)) := by
  have separate (first second : Fin 12) (different : first ≠ second) :
      frame.keys.get first ≠ frame.keys.get second := distinctKeys distinct first second different
  have wordFits :
      (store.read (read frame.three)).toNat * (store.read (read frame.missPower)).toNat <
        2 ^ powerBits width phaseWidth := by
    rw [atIndex.three, atIndex.missPower]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) index)).trans_lt
      (retryPower_fits fits within)
  have tested := scaledComparison_bool frame store
    (separate ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide)) wordFits
  rw [atIndex.denominatorPower, atIndex.three, atIndex.missPower] at tested
  have preserved {shape : CShape} (other : CWriteRef ctx shape)
      (scratchApart : frame.scratch.key ≠ other.key)
      (runningApart : frame.running.key ≠ other.key) :
      (comparisonStore frame store).read (read other) = store.read (read other) :=
    comparisonStore_read_other frame store other scratchApart runningApart
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, tested⟩
  · rw [preserved frame.three (separate ⟨4, by decide⟩ ⟨6, by decide⟩ (by decide))
      (separate ⟨10, by decide⟩ ⟨6, by decide⟩ (by decide)), atIndex.three]
  · rw [preserved frame.miss (separate ⟨4, by decide⟩ ⟨7, by decide⟩ (by decide))
      (separate ⟨10, by decide⟩ ⟨7, by decide⟩ (by decide)), atIndex.miss]
  · rw [preserved frame.denominator (separate ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide))
      (separate ⟨10, by decide⟩ ⟨2, by decide⟩ (by decide)), atIndex.denominatorValue]
  · rw [preserved frame.missPower (separate ⟨4, by decide⟩ ⟨8, by decide⟩ (by decide))
      (separate ⟨10, by decide⟩ ⟨8, by decide⟩ (by decide)), atIndex.missPower]
  · rw [preserved frame.denominatorPower (separate ⟨4, by decide⟩ ⟨9, by decide⟩ (by decide))
      (separate ⟨10, by decide⟩ ⟨9, by decide⟩ (by decide)), atIndex.denominatorPower]
  · rw [preserved frame.count (separate ⟨4, by decide⟩ ⟨11, by decide⟩ (by decide))
      (separate ⟨10, by decide⟩ ⟨11, by decide⟩ (by decide)), atIndex.count]

private lemma advanced_at (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (distinct : frame.keys.Nodup) {numerator denominator index : Nat}
    (atIndex : PowersAt frame store numerator denominator index true)
    (fits : denominator < 2 ^ baseBits width phaseWidth)
    (within : index + 1 ≤ retryCapacity width) :
    PowersAt frame (advanceRecord (model := model) frame store).1 numerator denominator
      (index + 1) true := by
  have missFits : (store.read (read frame.missPower)).toNat *
      (store.read (read frame.miss)).toNat < 2 ^ powerBits width phaseWidth := by
    rw [atIndex.missPower, atIndex.miss, ← pow_succ]
    exact bound_power (Nat.sub_le _ _) fits within
  have denominatorFits : (store.read (read frame.denominatorPower)).toNat *
      (store.read (read frame.denominator)).toNat < 2 ^ powerBits width phaseWidth := by
    rw [atIndex.denominatorPower, atIndex.denominatorValue, ← pow_succ]
    exact bound_power le_rfl fits within
  have countFits : (store.read (read frame.count)).toNat + 1 < 2 ^ countBits width := by
    rw [atIndex.count]
    exact count_fits within
  have separate (first second : Fin 12) (different : first ≠ second) :
      frame.keys.get first ≠ frame.keys.get second := distinctKeys distinct first second different
  obtain ⟨missPower, denominatorPower, count⟩ :=
    advanceRecord_reads frame store distinct missFits denominatorFits countFits
  have preserved {shape : CShape} (other : CWriteRef ctx shape)
      (missApart : frame.missPower.key ≠ other.key)
      (denominatorApart : frame.denominatorPower.key ≠ other.key)
      (countApart : frame.count.key ≠ other.key) :
      (advanceRecord (model := model) frame store).1.read (read other) =
        store.read (read other) :=
    advanceRecord_read_other frame store other missApart denominatorApart countApart
  refine ⟨?_, ?_, ?_, ?_, ?_, count.trans (congrArg (· + 1) atIndex.count), ?_⟩
  · rw [preserved frame.three (separate ⟨8, by decide⟩ ⟨6, by decide⟩ (by decide))
      (separate ⟨9, by decide⟩ ⟨6, by decide⟩ (by decide))
      (separate ⟨11, by decide⟩ ⟨6, by decide⟩ (by decide)), atIndex.three]
  · rw [preserved frame.miss (separate ⟨8, by decide⟩ ⟨7, by decide⟩ (by decide))
      (separate ⟨9, by decide⟩ ⟨7, by decide⟩ (by decide))
      (separate ⟨11, by decide⟩ ⟨7, by decide⟩ (by decide)), atIndex.miss]
  · rw [preserved frame.denominator (separate ⟨8, by decide⟩ ⟨2, by decide⟩ (by decide))
      (separate ⟨9, by decide⟩ ⟨2, by decide⟩ (by decide))
      (separate ⟨11, by decide⟩ ⟨2, by decide⟩ (by decide)), atIndex.denominatorValue]
  · rw [missPower, atIndex.missPower, atIndex.miss, pow_succ]
  · rw [denominatorPower, atIndex.denominatorPower, atIndex.denominatorValue, pow_succ]
  · rw [preserved frame.running (separate ⟨8, by decide⟩ ⟨10, by decide⟩ (by decide))
      (separate ⟨9, by decide⟩ ⟨10, by decide⟩ (by decide))
      (separate ⟨11, by decide⟩ ⟨10, by decide⟩ (by decide)), atIndex.running]

private lemma round_before_first (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (distinct : frame.keys.Nodup) {numerator denominator index : Nat}
    (atIndex : PowersAt frame store numerator denominator index true)
    (fits : denominator < 2 ^ baseBits width phaseWidth)
    (within : index + 1 ≤ retryCapacity width) (fails : ¬ retryPasses numerator denominator index) :
    PowersAt frame (retryRoundRecord (model := model) frame store).1 numerator denominator
      (index + 1) true := by
  have tooLarge : denominator ^ index < 3 * (denominator - numerator) ^ index :=
    Nat.lt_of_not_ge fails
  have tested : PowersAt frame (comparisonStore frame store) numerator denominator index true := by
    simpa only [tooLarge, decide_true] using compared_at frame store distinct atIndex fits
      (Nat.le_of_succ_le within)
  rw [retryRoundRecord_active_store frame store atIndex.running]
  simpa only [tested.running, ↓reduceIte] using advanced_at frame _ distinct tested fits within

private lemma round_at_first (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (distinct : frame.keys.Nodup) {numerator denominator index : Nat}
    (atIndex : PowersAt frame store numerator denominator index true)
    (fits : denominator < 2 ^ baseBits width phaseWidth) (within : index ≤ retryCapacity width)
    (passes : retryPasses numerator denominator index) :
    PowersAt frame (retryRoundRecord (model := model) frame store).1 numerator denominator
      index false := by
  have notLarger : ¬ denominator ^ index < 3 * (denominator - numerator) ^ index :=
    Nat.not_lt.mpr passes
  have tested : PowersAt frame (comparisonStore frame store) numerator denominator index false := by
    simpa only [notLarger, decide_false] using
      compared_at frame store distinct atIndex fits within
  rw [retryRoundRecord_active_store frame store atIndex.running]
  simpa only [tested.running, Bool.false_eq_true, ite_false] using tested

private noncomputable def nextStore (frame : Frame ctx width phaseWidth)
    (store : Store ctx) : Store ctx :=
  (retryRoundRecord (model := model) frame store).1

/-- On each exact finite prefix of the real store iteration, the cursor and
the two powers agree with the least passing index, and later paths idle. -/
lemma retryLoop_prefix (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (distinct : frame.keys.Nodup) {numerator denominator first : Nat}
    (initial : PowersAt frame store numerator denominator 0 true)
    (fits : denominator < 2 ^ baseBits width phaseWidth)
    (passing : retryPasses numerator denominator first)
    (earlier : ∀ index < first, ¬ retryPasses numerator denominator index)
    (steps : Nat) (within : steps ≤ retryCapacity width) :
    PowersAt frame ((nextStore (model := model) frame)^[steps] store) numerator denominator
      (min steps first) (decide (steps ≤ first)) := by
  induction steps with
  | zero => simpa only [Function.iterate_zero_apply, Nat.zero_min, Nat.zero_le, decide_true]
      using initial
  | succ steps induction =>
      have prior := induction (Nat.le_of_succ_le within)
      rw [Function.iterate_succ_apply']
      rcases lt_trichotomy steps first with before | rfl | after
      · have atStep : PowersAt frame ((nextStore (model := model) frame)^[steps] store)
            numerator denominator steps true := by
          simpa only [min_eq_left before.le, before.le, decide_true] using prior
        have next := round_before_first frame _ distinct atStep fits within (earlier steps before)
        simpa only [nextStore, min_eq_left (Nat.succ_le_of_lt before),
          Nat.succ_le_of_lt before, decide_true] using next
      · have atStep : PowersAt frame ((nextStore (model := model) frame)^[steps] store)
            numerator denominator steps true := by
          simpa only [min_self, le_refl, decide_true] using prior
        have next := round_at_first frame _ distinct atStep fits (Nat.le_of_succ_le within) passing
        simpa only [nextStore, min_eq_right (Nat.le_succ _), Nat.not_succ_le_self, decide_false]
          using next
      · have atStep : PowersAt frame ((nextStore (model := model) frame)^[steps] store)
            numerator denominator first false := by
          simpa only [min_eq_right after.le, Nat.not_le.mpr after, decide_false] using prior
        have idle := retryRoundRecord_idle (model := model) frame _ atStep.running
        have finished : first < steps + 1 := after.trans (Nat.lt_succ_self _)
        simp only [nextStore, idle, min_eq_right finished.le, Nat.not_le.mpr finished, decide_false]
        exact atStep

/-- The bounded Store loop writes exactly the least passing integer count. -/
lemma retryLoop_count (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (distinct : frame.keys.Nodup) {numerator denominator : Nat}
    (initial : PowersAt frame store numerator denominator 0 true)
    (fits : denominator < 2 ^ baseBits width phaseWidth)
    (last : retryPasses numerator denominator (retryCapacity width)) :
    let result := (nextStore (model := model) frame)^[retryCapacity width] store
    (result.read (read frame.count)).toNat =
      integerRetryCount numerator denominator (retryCapacity width) := by
  obtain ⟨bound, passing, earlier⟩ := integerRetryCount_spec numerator denominator _ last
  have result := retryLoop_prefix frame store distinct initial fits passing earlier _ le_rfl
  simpa only [min_eq_right bound] using result.count

private lemma service_iteration (frame : Frame ctx width phaseWidth)
    (store : Store ctx) (service : model.HiddenState) (count : Nat) :
    (fun input => (retryRoundServiceRecord (model := model) frame input).1)^[count]
      (store, service) = ((nextStore (model := model) frame)^[count] store, service) :=
  BitWord.iterate_keep_right (nextStore (model := model) frame) count store service

/-- The exact interpreter record preserves the service and writes the actual
least passing count in the caller Store used by the continuation. -/
lemma retryLoopRecord_count (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (service : model.HiddenState) (distinct : frame.keys.Nodup) {numerator denominator : Nat}
    (initial : PowersAt frame store numerator denominator 0 true)
    (fits : denominator < 2 ^ baseBits width phaseWidth)
    (last : retryPasses numerator denominator (retryCapacity width)) :
    let result := retryLoopRecord (model := model) frame (retryCapacity width) (store, service)
    (result.1.1.read (read frame.count)).toNat =
      integerRetryCount numerator denominator (retryCapacity width) ∧
      result.1.2 = service := by
  simp only [retryLoopRecord, service_iteration]
  exact ⟨retryLoop_count frame store distinct initial fits last, trivial⟩

/-- All recorded iterations strictly after the first successful comparison
emit the identity path's empty trace. -/
lemma retryLoopRecord_idle_after (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (service : model.HiddenState) (distinct : frame.keys.Nodup) {numerator denominator : Nat}
    (initial : PowersAt frame store numerator denominator 0 true)
    (fits : denominator < 2 ^ baseBits width phaseWidth)
    (last : retryPasses numerator denominator (retryCapacity width))
    (index : Fin (retryCapacity width))
    (finished : integerRetryCount numerator denominator (retryCapacity width) < index.val) :
    (retryRound (model := model) frame).eventTrace
      ((retryLoopRecord (model := model) frame (retryCapacity width) (store, service)).2 index) =
      [] := by
  obtain ⟨_, passing, earlier⟩ := integerRetryCount_spec numerator denominator _ last
  have observed := retryLoop_prefix frame store distinct initial fits passing earlier
    index.val index.isLt.le
  have stopped : (((nextStore (model := model) frame)^[index.val] store).read
      (read frame.running)).toBool = false := by
    simpa only [Nat.not_le.mpr finished, decide_false] using observed.running
  change (retryRound (model := model) frame).eventTrace
    (retryRoundServiceRecord frame
      ((fun input => (retryRoundServiceRecord (model := model) frame input).1)^[index.val]
        (store, service))).2 = []
  rw [service_iteration]
  exact retryRoundRecord_idle_trace frame _ stopped

end QuantumAlg.FiniteCyclicDLP.Binary.RetryController
