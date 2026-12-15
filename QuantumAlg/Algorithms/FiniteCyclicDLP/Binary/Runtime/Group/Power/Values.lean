/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Group.Power
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Recovery.Native.Power.Values

/-! # The actual borrowed group values are used by the original finite-service power check -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalFiniteGroupOracle

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

universe u

variable {G : Type u} [Group G] [Fintype G] {gates : GateModel} {oracles : OracleModel}
    {ctx : RuntimeCtx .quantum}

private lemma groupQueryRecord_frame (query : Query (cardinality G)) (result : CWriteRef ctx .bit)
    (input : GroupStore G ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (aside : result.key ∉ observed.storageKeys) :
    (groupQueryRecord (gates := gates) (oracles := oracles) query result input).1.1.read observed =
      input.1.read observed :=
  Store.read_write_of_not_mem_storageKeys input.1 result (nextGroup query input.2).2 observed aside

variable (generator : CInputRef ctx (.finite (cardinality G))) (result : CWriteRef ctx .bit)

private lemma powerRecord_frame (bit : CInputRef ctx .bit) (input : GroupStore G ctx)
    {shape : CShape} (observed : CInputRef ctx shape) (aside : result.key ∉ observed.storageKeys) :
    (groupPowerRecord (gates := gates) (oracles := oracles) generator result bit input).1.1.read
      observed = input.1.read observed := by
  let square := groupQueryRecord (gates := gates) (oracles := oracles) .square result input
  have after := groupQueryRecord_frame (gates := gates) (oracles := oracles)
    .square result input observed aside
  change (groupMultiplyRecord (gates := gates) (oracles := oracles)
    generator result bit square.1).1.1.read observed = _
  unfold groupMultiplyRecord Circuit.conditionalClassicalStep
  cases (square.1.1.read bit).toBool with
  | false => exact after
  | true =>
    exact (groupQueryRecord_frame (gates := gates) (oracles := oracles)
      (.multiplyRight (square.1.1.read generator).toFin) result square.1 observed aside).trans after

private lemma powerRecord_hidden (bit : CInputRef ctx .bit) (input : GroupStore G ctx)
    (base : G) (exponent : Nat) (hidden : input.2 = encode G (base ^ exponent))
    (actual : input.1.read generator = .finite (encode G base))
    (stableGenerator : result.key ∉ generator.storageKeys)
    (stableBit : result.key ∉ bit.storageKeys) :
    (groupPowerRecord (gates := gates) (oracles := oracles) generator result bit input).1.2 =
      encode G (base ^ (2 * exponent + (input.1.read bit).toBool.toNat)) := by
  let square := groupQueryRecord (gates := gates) (oracles := oracles) .square result input
  have keepBit := groupQueryRecord_frame (gates := gates) (oracles := oracles)
    .square result input bit stableBit
  have keepBase := (groupQueryRecord_frame (gates := gates) (oracles := oracles)
    .square result input generator stableGenerator).trans actual
  have squared : square.1.2 = encode G (base ^ exponent * base ^ exponent) := by
    change encode G (decode G input.2 * decode G input.2) = _
    rw [hidden, decode_encode]
  change (groupMultiplyRecord (gates := gates) (oracles := oracles)
    generator result bit square.1).1.2 = _
  unfold groupMultiplyRecord Circuit.conditionalClassicalStep
  change square.1.1.read bit = input.1.read bit at keepBit
  rw [keepBit]
  cases live : (input.1.read bit).toBool with
  | false => simpa only [Bool.toNat_false, Nat.add_zero, two_mul, pow_add] using squared
  | true =>
    change encode G (decode G square.1.2 * decode G (square.1.1.read generator).toFin) = _
    change square.1.1.read generator = .finite (encode G base) at keepBase
    rw [squared, keepBase]
    simp [decode_encode, two_mul, pow_add, mul_assoc]

private lemma groupRange_frame (size : Nat) (bits : Fin size → CInputRef ctx .bit)
    (input : GroupStore G ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (aside : result.key ∉ observed.storageKeys) :
    (Circuit.forRangeRecord size
      (fun index => groupPowerStep (gates := gates) (oracles := oracles) generator (bits index)
        result)
      (fun index => groupPowerRecord generator result (bits index)) input).1.1.read observed =
      input.1.read observed := by
  induction size generalizing input with
  | zero => rfl
  | succ size ih =>
    exact (ih (bits := fun index => bits index.succ)
      (input := (groupPowerRecord (gates := gates) (oracles := oracles)
        generator result (bits 0) input).1)).trans
      (powerRecord_frame (gates := gates) (oracles := oracles) generator result (bits 0)
        input observed aside)

private lemma groupRange_hidden (size : Nat) (bits : Fin size → CInputRef ctx .bit)
    (input : GroupStore G ctx) (base : G) (exponent : Nat)
    (started : input.2 = encode G (base ^ exponent))
    (actual : input.1.read generator = .finite (encode G base))
    (generatorAside : result.key ∉ generator.storageKeys)
    (other : ∀ index, result.key ∉ (bits index).storageKeys) :
    (Circuit.forRangeRecord size
      (fun index => groupPowerStep (gates := gates) (oracles := oracles) generator (bits index)
        result)
      (fun index => groupPowerRecord generator result (bits index)) input).1.2 =
      encode G (base ^ ClassicalAlgorithms.TerminalDecode.accumulatorFold size exponent
        (fun index => (input.1.read (bits index)).toBool)) := by
  induction size generalizing input exponent with
  | zero =>
    simpa only [Circuit.forRangeRecord,
      ClassicalAlgorithms.TerminalDecode.accumulatorFold_zero] using started
  | succ size ih =>
    let middle := (groupPowerRecord (gates := gates) (oracles := oracles)
      generator result (bits 0) input).1
    have current := powerRecord_hidden (gates := gates) (oracles := oracles) generator result
      (bits 0) input base exponent started actual generatorAside (other 0)
    have baseStill := (powerRecord_frame (gates := gates) (oracles := oracles) generator
      result (bits 0) input generator generatorAside).trans actual
    have later := ih (bits := fun index => bits index.succ) (input := middle)
      (exponent := 2 * exponent + (input.1.read (bits 0)).toBool.toNat)
      current baseStill (fun index => other index.succ)
    have reads : (fun index : Fin size => (middle.1.read (bits index.succ)).toBool) =
        fun index : Fin size => (input.1.read (bits index.succ)).toBool := by
      funext index
      exact congrArg CShape.Value.toBool (powerRecord_frame (gates := gates) (oracles := oracles)
        generator result (bits 0) input (bits index.succ) (other index.succ))
    rw [reads] at later
    simpa only [Circuit.forRangeRecord, Circuit.sequenceRecord, Function.comp_def,
      ClassicalAlgorithms.TerminalDecode.accumulatorFold_succ] using later

/-- The original service power check changes only its dedicated Boolean result slot. -/
lemma groupCheck_keeps_read {width : Nat} (candidate : CInputRef ctx (.unsignedWord width))
    (target : CInputRef ctx (.finite (cardinality G))) (input : GroupStore G ctx)
    {shape : CShape} (observed : CInputRef ctx shape) (aside : result.key ∉ observed.storageKeys) :
    (groupCheckRecord (gates := gates) (oracles := oracles) generator result candidate
      target input).1.1.read observed = input.1.read observed := by
  let reset := (groupQueryRecord (gates := gates) (oracles := oracles) .reset result input).1
  let scanned := (groupScanRecord (gates := gates) (oracles := oracles)
    generator result candidate reset).1
  have exactEq := groupQueryRecord_frame (gates := gates) (oracles := oracles)
    (.equals (scanned.1.read target).toFin) result scanned observed aside
  have scannedFrame := groupRange_frame (gates := gates) (oracles := oracles)
    generator result width (fun index => .wordBitGet candidate index) reset observed aside
  have preserved := groupQueryRecord_frame (gates := gates) (oracles := oracles)
    .reset result input observed aside
  exact exactEq.trans (scannedFrame.trans preserved)

/-- The actual original-service query checks the candidate against the actual borrowed target. -/
lemma groupCheck_value {width : Nat} (candidate : CInputRef ctx (.unsignedWord width))
    (target : CInputRef ctx (.finite (cardinality G))) (input : GroupStore G ctx)
    (base goal : G) (readBase : input.1.read generator = .finite (encode G base))
    (readGoal : input.1.read target = .finite (encode G goal))
    (generatorAside : result.key ∉ generator.storageKeys)
    (candidateAside : result.key ∉ candidate.storageKeys)
    (targetAside : result.key ∉ target.storageKeys) :
    (groupCheckRecord (gates := gates) (oracles := oracles) generator result candidate
      target input).1.1.read (.storage result.toCStorageRef) =
      .bit (decide (base ^ (input.1.read candidate).toNat = goal)) := by
  let reset := (groupQueryRecord (gates := gates) (oracles := oracles) .reset result input).1
  let scanned := (groupScanRecord (gates := gates) (oracles := oracles)
    generator result candidate reset).1
  have baseAfter := (groupQueryRecord_frame (gates := gates) (oracles := oracles)
    .reset result input generator generatorAside).trans readBase
  have candidateAfter := groupQueryRecord_frame (gates := gates) (oracles := oracles)
    .reset result input candidate candidateAside
  have hidden := groupRange_hidden (gates := gates) (oracles := oracles) generator result width
    (fun index => .wordBitGet candidate index) reset base 0 (by simp [reset, groupQueryRecord,
      nextGroup]) baseAfter generatorAside (fun _ => candidateAside)
  have computed : scanned.2 = encode G (base ^ (input.1.read candidate).toNat) := by
    refine hidden.trans ?_
    change _ = encode G (base ^ (input.1.read candidate).toNat)
    exact congrArg (fun amount => encode G (base ^ amount))
      ((OrderRecovery.Native.word_accumulatorFold_eq_toNat (reset.1.read candidate)).trans
        (congrArg CShape.Value.toNat candidateAfter))
  have goalAfter : scanned.1.read target = .finite (encode G goal) :=
    (groupRange_frame (gates := gates) (oracles := oracles) generator result width
      (fun index => .wordBitGet candidate index) reset target targetAside).trans
      ((groupQueryRecord_frame (gates := gates) (oracles := oracles)
        .reset result input target targetAside).trans readGoal)
  change (scanned.1.write result (.bit (equalResult G scanned.2
    (scanned.1.read target).toFin))).read (.storage result.toCStorageRef) = _
  rw [Store.read_write_same, computed, goalAfter]
  simp [equalResult, encode_inj]

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
