/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Record
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Widths
import all QuantumAlg.Core.Algorithm.ClassicalOp
import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record
import all QuantumAlg.Core.Execution.Store
import all QuantumAlg.Core.Execution.Store.Read

/-!
# Actual native store record of the capped prime scan

The prime schedule is fixed by the available width. The real runtime order
and the actual remainder flag select the branch. That branch uses the full
prime for the denominator before consuming its predecessor in the numerator.
-/

namespace QuantumAlg.FiniteCyclicDLP.Binary.RetryController

open Execution
open scoped BigOperators

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width phaseWidth : Nat}

private def primeUpdateRecord (frame : Frame ctx width phaseWidth) :
    Store ctx → Store ctx × (primeUpdate (model := model) frame).Path :=
  Circuit.sequenceStoreRecord (binary .mulLow frame.denominator frame.prime frame.denominator)
    ((unary .decrement frame.prime).seq
      (binary .mulLow frame.numerator frame.prime frame.numerator))
    (BitWord.instructionStep (binaryOp .mulLow frame.denominator frame.prime frame.denominator))
    (Circuit.sequenceStoreRecord (unary .decrement frame.prime)
      (binary .mulLow frame.numerator frame.prime frame.numerator)
      (BitWord.instructionStep (unaryOp .decrement frame.prime))
      (BitWord.instructionStep (binaryOp .mulLow frame.numerator frame.prime frame.numerator)))

private lemma primeUpdate_execute (frame : Frame ctx width phaseWidth)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (primeUpdate (model := model) frame).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := primeUpdateRecord (model := model) frame entry.1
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

omit [BitWord.Selected model] in
private lemma decrement_read {bits : Nat} (store : Store ctx)
    (out : CWriteRef ctx (.unsignedWord bits)) (positive : 0 < (store.read (read out)).toNat) :
    ((store.applyOp (unaryOp .decrement out)).read (read out)).toNat =
      (store.read (read out)).toNat - 1 := by
  let value := (store.read (read out)).toNat
  have fits := (store.read (read out)).toNat_lt
  have oneFits : 1 < CShape.wordModulus bits := (show 1 ≤ value by omega).trans_lt fits
  change ((store.applyOp (unaryOp .decrement out)).read
    (.storage (unaryOp .decrement out).outputRef.toCStorageRef)).toNat = _
  rw [Store.read_applyOp_output]
  change (CShape.wordSub bits (store.read (read out)) (CShape.wordOfNat bits 1)).toNat = _
  simp only [CShape.wordSub, CShape.wordOfNat_val, Nat.mod_eq_of_lt oneFits]
  have split : value + CShape.wordModulus bits - 1 =
      value - 1 + CShape.wordModulus bits := by omega
  have bounded : value - 1 < CShape.wordModulus bits := (Nat.sub_le value 1).trans_lt fits
  rw [split, Nat.add_mod_right, Nat.mod_eq_of_lt bounded]

/-- After a selected prime the actual two accumulators use its exact factors. -/
lemma primeUpdateRecord_reads (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (distinct : frame.keys.Nodup) (prime : Nat) (primePositive : 0 < prime)
    (loaded : (store.read (read frame.prime)).toNat = prime)
    (denominatorFits : (store.read (read frame.denominator)).toNat * prime <
      2 ^ powerBits width phaseWidth)
    (numeratorFits : (store.read (read frame.numerator)).toNat * (prime - 1) <
      2 ^ powerBits width phaseWidth) :
    let result := (primeUpdateRecord (model := model) frame store).1
    (result.read (read frame.denominator)).toNat =
      (store.read (read frame.denominator)).toNat * prime ∧
    (result.read (read frame.numerator)).toNat =
      (store.read (read frame.numerator)).toNat * (prime - 1) := by
  let denOp := binaryOp .mulLow frame.denominator frame.prime frame.denominator
  let predOp := unaryOp .decrement frame.prime
  let numOp := binaryOp .mulLow frame.numerator frame.prime frame.numerator
  let withDenominator := store.applyOp denOp
  let withPredecessor := withDenominator.applyOp predOp
  let result := withPredecessor.applyOp numOp
  have separate (i j : Fin 12) (different : i ≠ j) :
      frame.keys.get i ≠ frame.keys.get j := distinctKeys distinct i j different
  have beforePredecessor := read_other store denOp frame.prime
    (separate ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide))
  have predecessorPositive : 0 < (withDenominator.read (read frame.prime)).toNat := by
    rw [beforePredecessor, loaded]
    exact primePositive
  change (result.read (read frame.denominator)).toNat = _ ∧
      (result.read (read frame.numerator)).toNat = _
  constructor
  · rw [read_other withPredecessor numOp frame.denominator
      (separate ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)),
      read_other withDenominator predOp frame.denominator
        (separate ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide))]
    change ((store.applyOp denOp).read (read frame.denominator)).toNat = _
    rw [mulLow_read, loaded, Nat.mod_eq_of_lt denominatorFits]
  · change ((withPredecessor.applyOp numOp).read (read frame.numerator)).toNat = _
    rw [mulLow_read,
      read_other withDenominator predOp frame.numerator
        (separate ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)),
      read_other store denOp frame.numerator
        (separate ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)),
      decrement_read withDenominator frame.prime predecessorPositive, beforePredecessor, loaded,
      Nat.mod_eq_of_lt numeratorFits]

/-- Store and complete chronological path of the actual prime test and update. -/
def primeRoundRecord (frame : Frame ctx width phaseWidth) (prime : Nat) :
    Store ctx → Store ctx × (primeRound (model := model) frame prime).Path :=
  let rem := binary (model := model) .remainder frame.loadedOrder frame.prime frame.scratch
  let equality := binary (model := model) .equal frame.scratch frame.zero frame.running
  let update := Circuit.ifBit (read frame.running) (primeUpdate (model := model) frame) (.id ctx)
  Circuit.sequenceStoreRecord (load frame.prime prime) (rem.seq (equality.seq update))
    (loadRecord frame.prime prime)
    (Circuit.sequenceStoreRecord rem (equality.seq update)
      (BitWord.instructionStep (binaryOp .remainder frame.loadedOrder frame.prime frame.scratch))
      (Circuit.sequenceStoreRecord equality update
        (BitWord.instructionStep (binaryOp .equal frame.scratch frame.zero frame.running))
        (Circuit.ifBitStoreRecord (read frame.running) (primeUpdate frame) (.id ctx)
          (primeUpdateRecord frame) idRecord)))

/-- The real prime round maps each caller-store block and keeps its
external reference, persistent service state, and complete previous history. -/
lemma primeRound_execute (frame : Frame ctx width phaseWidth) (prime : Nat)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (primeRound (model := model) frame prime).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := primeRoundRecord (model := model) frame prime entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  apply Circuit.execute_sequenceStoreRecord
  · intro reference history _ input
    exact load_execute frame.prime prime environment reference input
  · intro reference history _ input
    apply Circuit.execute_sequenceStoreRecord
    · intro reference history _ input
      exact BitWord.bitWord_instruction_execute _ environment input
    · intro reference history _ input
      apply Circuit.execute_sequenceStoreRecord
      · intro reference history _ input
        exact BitWord.bitWord_instruction_execute _ environment input
      · intro reference history _ input
        exact Circuit.execute_ifBitStoreRecord _ _ _ environment (primeUpdateRecord frame)
          idRecord (primeUpdate_execute frame environment) (id_execute environment) reference input

private def primeTestStore (frame : Frame ctx width phaseWidth) (prime : Nat)
    (store : Store ctx) : Store ctx :=
  let loaded := (loadRecord (model := model) frame.prime prime store).1
  let residue := loaded.applyOp (binaryOp .remainder frame.loadedOrder frame.prime frame.scratch)
  residue.applyOp (binaryOp .equal frame.scratch frame.zero frame.running)

omit [BitWord.Selected model] in
private lemma remainder_read {bits : Nat} (store : Store ctx)
    (left right out : CWriteRef ctx (.unsignedWord bits)) :
    ((store.applyOp (binaryOp .remainder left right out)).read (read out)).toNat =
      ((store.read (read left)).toNat % (store.read (read right)).toNat) % 2 ^ bits := by
  change ((store.applyOp (binaryOp .remainder left right out)).read
    (.storage (binaryOp .remainder left right out).outputRef.toCStorageRef)).toNat = _
  rw [Store.read_applyOp_output]
  rfl

omit [BitWord.Selected model] in
private lemma equal_read {bits : Nat} (store : Store ctx)
    (left right : CWriteRef ctx (.unsignedWord bits)) (out : CWriteRef ctx .bit) :
    ((store.applyOp (binaryOp .equal left right out)).read (read out)).toBool =
      decide ((store.read (read left)).toNat = (store.read (read right)).toNat) := by
  change ((store.applyOp (binaryOp .equal left right out)).read
    (.storage (binaryOp .equal left right out).outputRef.toCStorageRef)).toBool = _
  rw [Store.read_applyOp_output]
  rfl

/-- The actual equality flag checks divisibility of the original order,
with the residue obtained from the loaded prime and workspace zero word. -/
lemma primeTestStore_flag (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (distinct : frame.keys.Nodup) {prime : Nat} (member : prime ∈ smallPrimes width)
    (zero : (store.read (read frame.zero)).toNat = 0) :
    ((primeTestStore (model := model) frame prime store).read (read frame.running)).toBool =
      decide (prime ∣ (store.read (read frame.loadedOrder)).toNat) := by
  let loaded := (loadRecord (model := model) frame.prime prime store).1
  let remOp := binaryOp .remainder frame.loadedOrder frame.prime frame.scratch
  let residue := loaded.applyOp remOp
  have separate (i j : Fin 12) (different : i ≠ j) :
      frame.keys.get i ≠ frame.keys.get j := distinctKeys distinct i j different
  have loaded_read {shape : CShape} (other : CWriteRef ctx shape)
      (different : frame.prime.key ≠ other.key) :
      loaded.read (read other) = store.read (read other) :=
    loadRecord_read_other frame.prime prime store _
      (by simpa only [read, CInputRef.storageKeys, List.mem_singleton] using different)
  have fits : prime < 2 ^ powerBits width phaseWidth := prime_fits member
  have loadedPrime : (loaded.read (read frame.prime)).toNat = prime := by
    change ((loadRecord (model := model) frame.prime prime store).1.read
      (read frame.prime)).toNat = prime
    rw [loadRecord_read, Nat.mod_eq_of_lt fits]
  have modFits : (store.read (read frame.loadedOrder)).toNat % prime <
      2 ^ powerBits width phaseWidth :=
    (Nat.mod_lt _ (mem_smallPrimes.mp member).2.pos).trans fits
  unfold primeTestStore
  rw [equal_read]
  change decide ((residue.read (read frame.scratch)).toNat =
    (residue.read (read frame.zero)).toNat) = _
  rw [read_other loaded remOp frame.zero (separate ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)),
    loaded_read frame.zero (separate ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)), zero,
    remainder_read, loaded_read frame.loadedOrder (separate ⟨3, by decide⟩ ⟨0, by decide⟩
      (by decide)), loadedPrime, Nat.mod_eq_of_lt modFits]
  exact decide_eq_decide.mpr Nat.dvd_iff_mod_eq_zero.symm

private lemma primeTestStore_read_other (frame : Frame ctx width phaseWidth) (prime : Nat)
    (store : Store ctx) {shape : CShape} (other : CWriteRef ctx shape)
    (primeApart : frame.prime.key ≠ other.key) (scratchApart : frame.scratch.key ≠ other.key)
    (runningApart : frame.running.key ≠ other.key) :
    (primeTestStore (model := model) frame prime store).read (read other) =
      store.read (read other) := by
  let loaded := (loadRecord (model := model) frame.prime prime store).1
  let remOp := binaryOp .remainder frame.loadedOrder frame.prime frame.scratch
  let eqOp := binaryOp .equal frame.scratch frame.zero frame.running
  change ((loaded.applyOp remOp).applyOp eqOp).read (read other) = _
  rw [read_other (loaded.applyOp remOp) eqOp other runningApart,
    read_other loaded remOp other scratchApart]
  exact loadRecord_read_other frame.prime prime store _
      (by simpa only [read, CInputRef.storageKeys, List.mem_singleton] using primeApart)

private lemma primeTestStore_prime (frame : Frame ctx width phaseWidth)
    (store : Store ctx) (distinct : frame.keys.Nodup) {prime : Nat}
    (member : prime ∈ smallPrimes width) :
    ((primeTestStore (model := model) frame prime store).read (read frame.prime)).toNat =
      prime := by
  let loaded := (loadRecord (model := model) frame.prime prime store).1
  let remOp := binaryOp .remainder frame.loadedOrder frame.prime frame.scratch
  let eqOp := binaryOp .equal frame.scratch frame.zero frame.running
  have apart (i j : Fin 12) (different : i ≠ j) :
      frame.keys.get i ≠ frame.keys.get j := distinctKeys distinct i j different
  change (((loaded.applyOp remOp).applyOp eqOp).read (read frame.prime)).toNat = _
  rw [read_other (loaded.applyOp remOp) eqOp frame.prime
      (apart ⟨10, by decide⟩ ⟨3, by decide⟩ (by decide)),
    read_other loaded remOp frame.prime (apart ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide))]
  have fits : prime < 2 ^ powerBits width phaseWidth := prime_fits member
  change ((loadRecord (model := model) frame.prime prime store).1.read (read frame.prime)).toNat = _
  rw [loadRecord_read, Nat.mod_eq_of_lt fits]

private lemma primeUpdateRecord_read_other (frame : Frame ctx width phaseWidth)
    (store : Store ctx) {shape : CShape} (other : CWriteRef ctx shape)
    (denApart : frame.denominator.key ≠ other.key) (primeApart : frame.prime.key ≠ other.key)
    (numApart : frame.numerator.key ≠ other.key) :
    (primeUpdateRecord (model := model) frame store).1.read (read other) =
      store.read (read other) := by
  let denOp := binaryOp .mulLow frame.denominator frame.prime frame.denominator
  let predOp := unaryOp .decrement frame.prime
  let numOp := binaryOp .mulLow frame.numerator frame.prime frame.numerator
  let denStore := store.applyOp denOp
  let predStore := denStore.applyOp predOp
  change (predStore.applyOp numOp).read (read other) = _
  rw [read_other predStore numOp other numApart, read_other denStore predOp other primeApart,
    read_other store denOp other denApart]

private lemma primeRoundRecord_store (frame : Frame ctx width phaseWidth) (prime : Nat)
    (store : Store ctx) :
    let tested := primeTestStore (model := model) frame prime store
    (primeRoundRecord (model := model) frame prime store).1 =
      if (tested.read (read frame.running)).toBool then
        (primeUpdateRecord (model := model) frame tested).1 else tested := by
  let tested := primeTestStore (model := model) frame prime store
  change (Circuit.ifBitStoreRecord (read frame.running) (primeUpdate frame) (.id ctx)
    (primeUpdateRecord frame) idRecord tested).1 = _
  simp only [Circuit.ifBitStoreRecord_store, idRecord]
  rfl

/-- The three inputs to the fraction carry exact natural-number values while
the real prime round continues reading the unchanged order and zero cells. -/
structure FractionAt (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (order numerator denominator : Nat) : Prop where
  orderValue : (store.read (read frame.loadedOrder)).toNat = order
  numeratorValue : (store.read (read frame.numerator)).toNat = numerator
  denominatorValue : (store.read (read frame.denominator)).toNat = denominator
  zeroValue : (store.read (read frame.zero)).toNat = 0

/-- One paid prime step updates both accumulators exactly on the divisible arm. -/
lemma primeRoundRecord_values (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (distinct : frame.keys.Nodup) {order numerator denominator prime : Nat}
    (before : FractionAt frame store order numerator denominator)
    (member : prime ∈ smallPrimes width)
    (numFits : prime ∣ order → numerator * (prime - 1) < 2 ^ powerBits width phaseWidth)
    (denFits : prime ∣ order → denominator * prime < 2 ^ powerBits width phaseWidth) :
    FractionAt frame (primeRoundRecord (model := model) frame prime store).1 order
      (if prime ∣ order then numerator * (prime - 1) else numerator)
      (if prime ∣ order then denominator * prime else denominator) := by
  let tested := primeTestStore (model := model) frame prime store
  have apart (i j : Fin 12) (different : i ≠ j) :
      frame.keys.get i ≠ frame.keys.get j := distinctKeys distinct i j different
  have preserved {shape : CShape} (other : CWriteRef ctx shape)
      (primeApart : frame.prime.key ≠ other.key) (scratchApart : frame.scratch.key ≠ other.key)
      (runningApart : frame.running.key ≠ other.key) :
      tested.read (read other) = store.read (read other) :=
    primeTestStore_read_other frame prime store other primeApart scratchApart runningApart
  have testedOrder : (tested.read (read frame.loadedOrder)).toNat = order := by
    rw [preserved frame.loadedOrder (apart ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide))
      (apart ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide))
      (apart ⟨10, by decide⟩ ⟨0, by decide⟩ (by decide)), before.orderValue]
  have testedZero : (tested.read (read frame.zero)).toNat = 0 := by
    rw [preserved frame.zero (apart ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide))
      (apart ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide))
      (apart ⟨10, by decide⟩ ⟨5, by decide⟩ (by decide)), before.zeroValue]
  have testedNum : (tested.read (read frame.numerator)).toNat = numerator := by
    rw [preserved frame.numerator (apart ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide))
      (apart ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide))
      (apart ⟨10, by decide⟩ ⟨1, by decide⟩ (by decide)), before.numeratorValue]
  have testedDen : (tested.read (read frame.denominator)).toNat = denominator := by
    rw [preserved frame.denominator (apart ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide))
      (apart ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide))
      (apart ⟨10, by decide⟩ ⟨2, by decide⟩ (by decide)), before.denominatorValue]
  have flag : (tested.read (read frame.running)).toBool = decide (prime ∣ order) := by
    simpa only [before.orderValue] using primeTestStore_flag frame store distinct member
      before.zeroValue
  rw [primeRoundRecord_store]
  by_cases divides : prime ∣ order
  · have denWordFits : (tested.read (read frame.denominator)).toNat * prime <
        2 ^ powerBits width phaseWidth := by simpa only [testedDen] using denFits divides
    have numWordFits : (tested.read (read frame.numerator)).toNat * (prime - 1) <
        2 ^ powerBits width phaseWidth := by simpa only [testedNum] using numFits divides
    have primeRead := primeTestStore_prime frame store distinct member
    obtain ⟨newDen, newNum⟩ := primeUpdateRecord_reads frame tested distinct prime
      (mem_smallPrimes.mp member).2.pos primeRead denWordFits numWordFits
    change FractionAt frame (if (tested.read (read frame.running)).toBool then
        (primeUpdateRecord (model := model) frame tested).1 else tested) order _ _
    simp only [flag, divides, decide_true, ↓reduceIte]
    refine ⟨?_, newNum.trans (congrArg (· * (prime - 1)) testedNum),
      newDen.trans (congrArg (· * prime) testedDen), ?_⟩
    · rw [primeUpdateRecord_read_other frame tested frame.loadedOrder
        (apart ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide))
        (apart ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide))
        (apart ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)), testedOrder]
    · rw [primeUpdateRecord_read_other frame tested frame.zero
        (apart ⟨2, by decide⟩ ⟨5, by decide⟩ (by decide))
        (apart ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide))
        (apart ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)), testedZero]
  · change FractionAt frame (if (tested.read (read frame.running)).toBool then
        (primeUpdateRecord (model := model) frame tested).1 else tested) order _ _
    simp only [flag, divides, decide_false, ↓reduceIte]
    exact ⟨testedOrder, testedNum, testedDen, testedZero⟩

/-- Full selected-path record of the fixed small-prime schedule. -/
def scanPrimesRecord (frame : Frame ctx width phaseWidth) : (primes : List Nat) →
    Store ctx → Store ctx × (scanPrimes (model := model) frame primes).Path
  | [] => idRecord
  | prime :: rest =>
      Circuit.sequenceStoreRecord (primeRound frame prime) (scanPrimes frame rest)
        (primeRoundRecord frame prime) (scanPrimesRecord frame rest)

/-- The static prime schedule consumes its actual earlier writes at every step. -/
lemma scanPrimes_execute (frame : Frame ctx width phaseWidth) (primes : List Nat)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (scanPrimes (model := model) frame primes).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := scanPrimesRecord (model := model) frame primes entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  induction primes generalizing Reference History with
  | nil => exact id_execute environment Reference state
  | cons prime rest induction =>
      apply Circuit.execute_sequenceStoreRecord
      · intro reference history _ input
        exact primeRound_execute frame prime environment reference input
      · intro reference history _ input
        exact induction reference input

private def selectedFactors (order : Nat) (primes : List Nat) : Finset Nat :=
  (primes.filter (fun p => decide (p ∣ order))).toFinset

/-- Prefix products already computed in the two real arithmetic cells. -/
private def fractionProducts (frame : Frame ctx width phaseWidth) (store : Store ctx)
    (order : Nat) (factors : Finset Nat) : Prop :=
  FractionAt frame store order
    (order ^ 2 * ∏ p ∈ factors, (p - 1)) (4 * (2 ^ phaseWidth) ^ 2 * ∏ p ∈ factors, p)

private lemma scanPrimesRecord_products (frame : Frame ctx width phaseWidth)
    (store : Store ctx) (distinct : frame.keys.Nodup) {order : Nat} (positive : 0 < order)
    (orderFits : order ≤ 2 ^ width) (phaseFits : order ≤ 2 ^ phaseWidth)
    (primes : List Nat) (scheduled : ∀ p ∈ primes, p ∈ smallPrimes width)
    (unique : primes.Nodup) (used : Finset Nat)
    (subset : used ⊆ smallOrderPrimeFactors order width) (fresh : ∀ p ∈ primes, p ∉ used)
    (initial : fractionProducts frame store order used) :
    fractionProducts frame (scanPrimesRecord (model := model) frame primes store).1 order
      (used ∪ selectedFactors order primes) := by
  induction primes generalizing used store with
  | nil => simpa [scanPrimesRecord, idRecord, selectedFactors] using initial
  | cons prime rest induction =>
      classical
      let nextFactors := if prime ∣ order then insert prime used else used
      have primeScheduled : prime ∈ smallPrimes width := scheduled prime (by simp)
      have primeFresh : prime ∉ used := fresh prime (by simp)
      have extended (divides : prime ∣ order) :
          insert prime used ⊆ smallOrderPrimeFactors order width := by
        apply Finset.insert_subset_iff.mpr
        refine ⟨(mem_smallOrderPrimeFactors positive).2 ?_, subset⟩
        have admissible := mem_smallPrimes.mp primeScheduled
        exact ⟨admissible.2, divides, admissible.1⟩
      have poolFits (divides : prime ∣ order) :=
        prefix_words_fit positive orderFits phaseFits (insert prime used) (extended divides)
      have updated := primeRoundRecord_values frame store distinct initial primeScheduled
        (fun divides => by
          simpa only [Finset.prod_insert primeFresh, mul_assoc, mul_left_comm, mul_comm]
            using (poolFits divides).1)
        (fun divides => by
          simpa only [Finset.prod_insert primeFresh, mul_assoc, mul_left_comm, mul_comm]
            using (poolFits divides).2)
      have step : fractionProducts frame (primeRoundRecord (model := model) frame prime store).1
          order nextFactors := by
        by_cases divides : prime ∣ order <;>
          simpa only [fractionProducts, nextFactors, divides, ite_true, ite_false,
            Finset.prod_insert primeFresh, mul_assoc, mul_left_comm, mul_comm] using updated
      have nextSubset : nextFactors ⊆ smallOrderPrimeFactors order width := by
        by_cases divides : prime ∣ order
        · simpa only [nextFactors, divides, ite_true] using extended divides
        · simpa only [nextFactors, divides, ite_false] using subset
      have nextFresh (p : Nat) (present : p ∈ rest) : p ∉ nextFactors := by
        have distinctPrime : p ≠ prime := fun same => (List.nodup_cons.mp unique).1
          (same ▸ present)
        have unused : p ∉ used := fresh p (by simp [present])
        by_cases divides : prime ∣ order <;> simp [nextFactors, divides, distinctPrime, unused]
      have final := induction (primeRoundRecord (model := model) frame prime store).1
        (fun p present => scheduled p (by simp [present])) (List.nodup_cons.mp unique).2
        nextFactors nextSubset nextFresh step
      have sameFactors : nextFactors ∪ selectedFactors order rest =
          used ∪ selectedFactors order (prime :: rest) := by
        by_cases divides : prime ∣ order
        · ext p
          simp [nextFactors, selectedFactors, divides]
        · ext p
          simp [nextFactors, selectedFactors, divides]
      rw [sameFactors] at final
      exact final

/-- From the actual borrowed order through the two real fraction outputs. -/
def fractionRecord (order : CInputRef ctx (.unsignedWord (width + 1)))
    (frame : Frame ctx width phaseWidth) :
    Store ctx → Store ctx × (fraction (model := model) order frame).Path :=
  let copy := ClassicalOp.wordResize (width + 1) (powerBits width phaseWidth) ctx
    order frame.loadedOrder
  let square := binaryOp .mulLow frame.loadedOrder frame.loadedOrder frame.numerator
  let seedDenominator := 4 * (2 ^ phaseWidth) ^ 2
  let loadDenominator := load (model := model) frame.denominator seedDenominator
  let loadZero := load (model := model) frame.zero 0
  let schedule := smallPrimes width
  let scan := scanPrimes (model := model) frame schedule
  Circuit.sequenceStoreRecord (BitWord.instruction copy)
    ((BitWord.instruction square).seq (loadDenominator.seq (loadZero.seq scan)))
    (BitWord.instructionStep copy)
    (Circuit.sequenceStoreRecord (BitWord.instruction square)
      (loadDenominator.seq (loadZero.seq scan)) (BitWord.instructionStep square)
      (Circuit.sequenceStoreRecord loadDenominator (loadZero.seq scan)
        (loadRecord frame.denominator seedDenominator)
        (Circuit.sequenceStoreRecord loadZero scan (loadRecord frame.zero 0)
          (scanPrimesRecord frame schedule))))

/-- The fraction setup has one full store record for the actual interpreter. -/
lemma fraction_execute (order : CInputRef ctx (.unsignedWord (width + 1)))
    (frame : Frame ctx width phaseWidth) (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (fraction (model := model) order frame).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := fractionRecord (model := model) order frame entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  apply Circuit.execute_sequenceStoreRecord
  · intro reference history _ input
    exact BitWord.bitWord_instruction_execute _ environment input
  · intro reference history _ input
    apply Circuit.execute_sequenceStoreRecord
    · intro reference history _ input
      exact BitWord.bitWord_instruction_execute _ environment input
    · intro reference history _ input
      apply Circuit.execute_sequenceStoreRecord
      · intro reference history _ input
        exact load_execute frame.denominator _ environment reference input
      · intro reference history _ input
        apply Circuit.execute_sequenceStoreRecord
        · intro reference history _ input
          exact load_execute frame.zero 0 environment reference input
        · intro reference history _ input
          exact scanPrimes_execute frame (smallPrimes width) environment reference input

/-- The two actual accumulator words encode precisely the capped fraction. -/
lemma fractionRecord_values (orderRef : CInputRef ctx (.unsignedWord (width + 1)))
    (frame : Frame ctx width phaseWidth) (store : Store ctx) (distinct : frame.keys.Nodup)
    {order : Nat} (input : (store.read orderRef).toNat = order) (positive : 0 < order)
    (orderFits : order ≤ 2 ^ width) (phaseFits : order ≤ 2 ^ phaseWidth) :
    FractionAt frame (fractionRecord (model := model) orderRef frame store).1 order
      (cappedRetryNumerator order width) (cappedRetryDenominator order width phaseWidth) := by
  let copy := ClassicalOp.wordResize (width + 1) (powerBits width phaseWidth)
    ctx orderRef frame.loadedOrder
  let square := binaryOp .mulLow frame.loadedOrder frame.loadedOrder frame.numerator
  let denominator := 4 * (2 ^ phaseWidth) ^ 2
  let copied := store.applyOp copy
  let squared := copied.applyOp square
  let seeded := (loadRecord (model := model) frame.denominator denominator squared).1
  let zeroed := (loadRecord (model := model) frame.zero 0 seeded).1
  have apart (i j : Fin 12) (different : i ≠ j) :
      frame.keys.get i ≠ frame.keys.get j := distinctKeys distinct i j different
  have baseFits := prefix_words_fit positive orderFits phaseFits ∅ (Finset.empty_subset _)
  have squareFits : order ^ 2 < 2 ^ powerBits width phaseWidth := by
    simpa only [Finset.prod_empty, mul_one] using baseFits.1
  have denominatorFits : denominator < 2 ^ powerBits width phaseWidth := by
    simpa only [denominator, Finset.prod_empty, mul_one] using baseFits.2
  have wider : width < baseBits width phaseWidth := by unfold baseBits; omega
  have loadFits : order < 2 ^ powerBits width phaseWidth :=
    (orderFits.trans_lt ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).2 wider)).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (baseBits_le_powerBits width phaseWidth))
  have orderRead : (copied.read (read frame.loadedOrder)).toNat = order := by
    change ((store.applyOp copy).read (.storage copy.outputRef.toCStorageRef)).toNat = _
    rw [Store.read_applyOp_output]
    change (CShape.wordOfNat _ (store.read orderRef).toNat).toNat = _
    rw [CShape.wordOfNat_val, CShape.wordModulus, input, Nat.mod_eq_of_lt loadFits]
  have squareRead : (squared.read (read frame.numerator)).toNat = order ^ 2 := by
    change ((copied.applyOp square).read (read frame.numerator)).toNat = _
    rw [mulLow_read, orderRead, ← pow_two, Nat.mod_eq_of_lt squareFits]
  have separate {bits : Nat} (out : CWriteRef ctx (.unsignedWord bits)) (value : Nat)
      (before : Store ctx) {shape : CShape} (other : CWriteRef ctx shape)
      (ne : out.key ≠ other.key) :
      (loadRecord (model := model) out value before).1.read (read other) =
        before.read (read other) :=
    loadRecord_read_other out value before _
      (by simpa only [read, CInputRef.storageKeys, List.mem_singleton] using ne)
  have initial : fractionProducts frame zeroed order ∅ := by
    unfold fractionProducts
    simp only [Finset.prod_empty, mul_one]
    constructor
    · rw [separate frame.zero 0 seeded frame.loadedOrder (apart ⟨5, by decide⟩ ⟨0, by decide⟩
          (by decide)),
        separate frame.denominator denominator squared frame.loadedOrder (apart ⟨2, by decide⟩
          ⟨0, by decide⟩ (by decide)),
        read_other copied square frame.loadedOrder (apart ⟨1, by decide⟩ ⟨0, by decide⟩
          (by decide)), orderRead]
    · rw [separate frame.zero 0 seeded frame.numerator (apart ⟨5, by decide⟩ ⟨1, by decide⟩
          (by decide)),
        separate frame.denominator denominator squared frame.numerator (apart ⟨2, by decide⟩
          ⟨1, by decide⟩ (by decide)), squareRead]
    · rw [separate frame.zero 0 seeded frame.denominator (apart ⟨5, by decide⟩ ⟨2, by decide⟩
          (by decide)), loadRecord_read, Nat.mod_eq_of_lt denominatorFits]
    · rw [loadRecord_read, Nat.zero_mod]
  have final := scanPrimesRecord_products frame zeroed distinct positive orderFits phaseFits
    (smallPrimes width) (fun _ member => member) (smallPrimes_nodup width) ∅
    (Finset.empty_subset _) (by simp) initial
  have factors : selectedFactors order (smallPrimes width) = smallOrderPrimeFactors order width :=
    selectedPrimes_eq_factors positive
  change FractionAt frame (scanPrimesRecord frame (smallPrimes width) zeroed).1 order
    (cappedRetryNumerator order width) (cappedRetryDenominator order width phaseWidth)
  simpa only [Finset.empty_union, factors, fractionProducts, cappedRetryNumerator,
    cappedRetryDenominator, cappedTotientNumerator, cappedTotientDenominator] using final

end

end QuantumAlg.FiniteCyclicDLP.Binary.RetryController
