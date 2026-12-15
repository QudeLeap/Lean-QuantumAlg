/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Resources
import all QuantumAlg.Util.Nat.ChooseTwo

/-! # Native quantum coordinate projections of the exact capacity code -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine

open ClassicalRoutines

noncomputable section

variable (width : Nat) (event : Resource.Event (CapacityQuery.model width))
  (nonclassical : ∀ label, Resource.Event.classicalOperation label ≠ event)

include nonclassical

private lemma sampler_nonclassical :
    ResourcePool.count event
      (Sampler.Capacity.drawBudget (model := CapacityQuery.model width) width) = 0 := by
  have reverse : ∀ label, event ≠ Resource.Event.classicalOperation label :=
    fun label => Ne.symm (nonclassical label)
  simp_all [Sampler.Capacity.drawBudget, Sampler.Capacity.prepareBudget,
    Sampler.Capacity.slotBudget, Sampler.Capacity.prefixBudget, Sampler.Capacity.charge,
    Sampler.Capacity.Mask.eventBudget, Sampler.Capacity.Mask.initializedBudget,
    Sampler.Capacity.Mask.roundBudget, Sampler.Capacity.Mask.takenBudget,
    Sampler.Capacity.Mask.event, BitWidth.Clog.envelope, BitWidth.Clog.roundEnvelope,
    BitWidth.Clog.compareEnvelope, BitWidth.Clog.comparisonEvent, BitWidth.Clog.incrementEvent,
    ConstantWord.envelope, ConstantWord.bitEnvelope, ConstantWord.shiftEvent,
    ConstantWord.incrementEvent, TerminalDecode.envelope, TerminalDecode.bitEnvelope,
    TerminalDecode.shiftEvent, TerminalDecode.incrementEvent, FirstAccepted.nativeEnvelope,
    FirstAccepted.copyEvents, FirstAccepted.decisionEvents, Sampler.Proposal.comparisonEvents,
    Sampler.Decision.nativeEnvelope, Sampler.Decision.initializationEvents,
    Sampler.Decision.acceptedEnvelope, Sampler.Decision.comparisonEvents,
    Sampler.Decision.resultEnvelope, Sampler.Decision.unitEvents, Sampler.Decision.factorEvents,
    NumberTheory.GCD.nativeEnvelope, NumberTheory.GCD.initializationEvents,
    NumberTheory.GCD.remainderEvents, ResourcePool.scale, ResourcePool.count,
    ResourcePool.ofList, ResourcePool.singleton]

private lemma power_nonclassical (bits : Nat) :
    ResourcePool.count event
      (Modular.NativePower.Runtime.eventEnvelope (CapacityQuery.model width) width bits) = 0 := by
  have reverse : ∀ label, event ≠ Resource.Event.classicalOperation label :=
    fun label => Ne.symm (nonclassical label)
  simp_all [Modular.NativePower.Runtime.eventEnvelope, Modular.NativePower.exponentEnvelope,
    Modular.NativePower.bitEnvelope, Modular.NativePower.multiplyEnvelope, ResourcePool.scale,
    ResourcePool.count, ResourcePool.singleton]

private lemma order_nonclassical (bits : Nat) :
    ResourcePool.count event
      (OrderRecovery.Native.Runtime.eventEnvelope (CapacityQuery.model width) width bits) = 0 := by
  have selected (n : Nat) : ResourcePool.count event
      (OrderRecovery.Native.selectionEnvelope (CapacityQuery.model width) n) = 0 := by
    unfold OrderRecovery.Native.selectionEnvelope
    rw [ResourcePool.count_max]
    simp [OrderRecovery.Native.rejectionEvents, OrderRecovery.Native.acceptanceEvents,
      nonclassical]
  simp [OrderRecovery.Native.Runtime.eventEnvelope, OrderRecovery.Native.Runtime.visitEnvelope,
    OrderRecovery.Native.initializationEnvelope, OrderRecovery.Native.candidateEvents,
    OrderRecovery.Native.validationEvents, TerminalDecode.envelope, TerminalDecode.bitEnvelope,
    TerminalDecode.shiftEvent, TerminalDecode.incrementEvent, ConstantWord.envelope,
    ConstantWord.bitEnvelope, ConstantWord.shiftEvent, ConstantWord.incrementEvent,
    nonclassical, power_nonclassical width event nonclassical, selected]

private lemma recovery_nonclassical :
    ResourcePool.count event (CapacityRecovery.eventBudget (model := CapacityQuery.model width)
      width) = 0 := by
  have literal (n : Nat) : ResourcePool.count event
      (ConstantWord.envelope (CapacityQuery.model width) n) = 0 := by
    simp [ConstantWord.envelope, ConstantWord.bitEnvelope, ConstantWord.shiftEvent,
      ConstantWord.incrementEvent, nonclassical]
  have verify : ResourcePool.count event
      (PaidVerification.eventBudget (model := CapacityQuery.model width) (width + 1)) = 0 := by
    simp [PaidVerification.eventBudget, NumberTheory.FactorRange.eventBudget,
      NumberTheory.FactorRange.events, NumberTheory.NatModCheck.eventEnvelope, nonclassical]
  have packed : ResourcePool.count event
      (CapacityRecovery.packVerifiedBudget (model := CapacityQuery.model width) width) = 0 := by
    simp [CapacityRecovery.packVerifiedBudget, CapacityRecovery.packBudget,
      CapacityRecovery.charge, nonclassical]
  have verified : ResourcePool.count event
      (CapacityRecovery.verificationBudget (model := CapacityQuery.model width) width) = 0 := by
    simp [CapacityRecovery.verificationBudget, verify, packed]
  have gcd : ResourcePool.count event
      (NumberTheory.GCD.nativeEnvelope (CapacityQuery.model width) (width + 1)) = 0 := by
    simp [NumberTheory.GCD.nativeEnvelope, NumberTheory.GCD.initializationEvents,
      NumberTheory.GCD.remainderEvents, nonclassical]
  have adjacent (successor : Bool) : ResourcePool.count event
      (CapacityRecovery.adjacentBudget (model := CapacityQuery.model width) successor width) =
        0 := by
    cases successor <;>
      simp [CapacityRecovery.adjacentBudget, FactorRecovery.NativeAdjacentWord.eventEnvelope,
        CapacityRecovery.charge, gcd, nonclassical]
  have selection : ResourcePool.count event
      (CapacityRecovery.selectionBudget (model := CapacityQuery.model width) width) = 0 := by
    simp [CapacityRecovery.selectionBudget, adjacent, verify, packed, verified]
  have prefixed : ResourcePool.count event
      (CapacityRecovery.prefixBudget (model := CapacityQuery.model width) width) = 0 := by
    simp [CapacityRecovery.prefixBudget, CapacityRecovery.charge,
      order_nonclassical width event nonclassical, nonclassical]
  have half : ResourcePool.count event
      (CapacityRecovery.halfBudget (model := CapacityQuery.model width) width) = 0 := by
    simp [CapacityRecovery.halfBudget, CapacityRecovery.charge,
      power_nonclassical width event nonclassical, selection, nonclassical]
  have odd : ResourcePool.count event
      (CapacityRecovery.oddBudget (model := CapacityQuery.model width) width) = 0 := by
    simp [CapacityRecovery.oddBudget, CapacityRecovery.earlyBudget, CapacityRecovery.guardBudget,
      CapacityRecovery.rejectBudget, CapacityRecovery.packBudget, CapacityRecovery.charge,
      verified, prefixed, half, nonclassical]
  simp [CapacityRecovery.eventBudget, CapacityRecovery.evenBudget, CapacityRecovery.charge,
    odd, verified, literal, nonclassical]

/-- Classical loops leave the original three quantum contributions unchanged. -/
lemma eventBudget_nonclassical (count : Nat) :
    ResourcePool.count event (eventBudget width count) =
      ResourcePool.count event ((3 * width) • ResourcePool.singleton
        (model := CapacityQuery.model width) (.preparation (2 : ℕ+))) +
        count * (ResourcePool.count event
          (DeclaredSource.eventEnvelope width (2 * width) BitWord.model .empty) +
          (2 * width + 3 * width) * ResourcePool.count event
            (ResourcePool.singleton (model := CapacityQuery.model width) (.measurement (2 : ℕ+))) +
          (3 * width) * ResourcePool.count event
            (ResourcePool.singleton (model := CapacityQuery.model width)
              (.gate AlgorithmGate.Coordinate.singleQubit))) := by
  have reverse : ∀ label, event ≠ Resource.Event.classicalOperation label :=
    fun label => Ne.symm (nonclassical label)
  simp only [eventBudget, initialBudget, CapacityLoop.eventBudget, CapacityLoop.terminalBudget,
    CapacityRound.eventBudget, CapacityRound.observationBudget, CapacityRound.resetBudget,
    CapacityRound.readoutBudget, CapacityRound.feedbackBudget,
    ResourcePool.count_add, ResourcePool.count_scale, ResourcePool.count_nsmul,
    sampler_nonclassical width event nonclassical,
    recovery_nonclassical width event nonclassical]
  simp_all [FirstAccepted.Direct.copyTrace, ResourcePool.ofList, ResourcePool.singleton,
    ResourcePool.count]
  ring_nf
  simp

omit nonclassical

/-- The same native query token is charged at most once per actual chronological attempt. -/
lemma eventBudget_queries (width count : Nat) :
    ResourcePool.count (model := CapacityQuery.model width)
      (.oracle DeclaredSource.Coordinate.modularExponentiation) (eventBudget width count) =
        count := by
  rw [eventBudget_nonclassical width _ (fun _ impossible => by cases impossible) count]
  simp [DeclaredSource.eventEnvelope, ResourcePool.count_singleton, ResourcePool.count_nsmul]

/-- Preparations use only the one original binary bank. -/
lemma eventBudget_preparations (width count : Nat) (dimension : ℕ+) :
    ResourcePool.count (model := CapacityQuery.model width) (.preparation dimension)
      (eventBudget width count) = if 2 = dimension then 3 * width else 0 := by
  rw [eventBudget_nonclassical width _ (fun _ impossible => by cases impossible) count]
  have equal : (Resource.Event.preparation (model := CapacityQuery.model width) (2 : ℕ+) =
      .preparation dimension) ↔ (2 : ℕ+) = dimension := by
    constructor
    · intro same
      injection same
    · intro same
      rw [same]
  simp [DeclaredSource.eventEnvelope, ResourcePool.count_singleton, ResourcePool.count_nsmul, equal]

/-- The physical readout and reset measurements use their original binary dimensions. -/
lemma eventBudget_measurements (width count : Nat) (dimension : ℕ+) :
    ResourcePool.count (model := CapacityQuery.model width) (.measurement dimension)
      (eventBudget width count) = if 2 = dimension then count * (5 * width) else 0 := by
  rw [eventBudget_nonclassical width _ (fun _ impossible => by cases impossible) count]
  have widths : 2 * width + 3 * width = 5 * width := by omega
  have equal : (Resource.Event.measurement (model := CapacityQuery.model width) (2 : ℕ+) =
      .measurement dimension) ↔ (2 : ℕ+) = dimension := by
    constructor
    · intro same
      injection same
    · intro same
      rw [same]
  simp [DeclaredSource.eventEnvelope, ResourcePool.count_singleton, ResourcePool.count_nsmul,
    widths, mul_ite, equal]

/-- Native inverse Fourier gates, phase preparation and all reset corrections. -/
private lemma native_gate_polynomials (width : Nat) :
    2 * (2 * width).choose 2 + 3 * (2 * width / 2) = 4 * width ^ 2 + width ∧
      2 * (2 * width) + 3 * (2 * width).choose 2 + 3 * width =
        6 * width ^ 2 + 4 * width := by
  have square : 2 * (2 * width).choose 2 + 2 * width = 4 * width ^ 2 := by
    rw [ChooseTwo.twice_choose_two]
    cases width with
    | zero => rfl
    | succ width =>
        rw [show 2 * (width + 1) - 1 = 2 * width + 1 by omega]
        ring
  omega

/-- The original structured H, Fourier and bank-reset words preserve their three gate counts. -/
lemma eventBudget_gates (width count : Nat) (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := CapacityQuery.model width) (.gate coordinate)
      (eventBudget width count) =
        count * (match coordinate with
          | .toffoli => 0
          | .cnot => 4 * width ^ 2 + width
          | .singleQubit => 6 * width ^ 2 + 4 * width) := by
  rw [eventBudget_nonclassical width _ (fun _ impossible => by cases impossible) count]
  obtain ⟨cnot, single⟩ := native_gate_polynomials width
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at cnot
  cases coordinate with
  | toffoli => simp [DeclaredSource.eventEnvelope, Resource.Event.gate.injEq]
  | cnot => simp [DeclaredSource.eventEnvelope, Resource.Event.gate.injEq, cnot]
  | singleQubit =>
      simp [DeclaredSource.eventEnvelope, Resource.Event.gate.injEq, single]

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine
