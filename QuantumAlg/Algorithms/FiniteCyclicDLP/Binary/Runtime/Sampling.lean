/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.ConstantWord.Circuit
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Execution.Store.Read

/-! # A fixed sampling bound drives only the live paid retry selection -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines

noncomputable section

variable {kind : ProblemKind}

/-- The stored count comes from the paid retry controller. The slot and comparison cells are
separate fixed-shape destinations in the caller's actual workspace. -/
structure RetryReads (ctx : RuntimeCtx kind) (countWidth : Nat) where
  count : CInputRef ctx (.unsignedWord countWidth)
  slot : CWriteRef ctx (.unsignedWord countWidth)
  active : CWriteRef ctx .bit
  slot_distinct : slot.key ∉ count.storageKeys
  active_distinct : active.key ∉ count.storageKeys

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {countWidth : Nat}

private def activeInput (reads : RetryReads ctx countWidth) :
    CInputRef ctx .bit :=
  .storage reads.active.toCStorageRef

private def compareOp (reads : RetryReads ctx countWidth) :
    ClassicalOp (.product (.unsignedWord countWidth) (.unsignedWord countWidth)) .bit
      ctx ctx :=
  .wordBinary .lessThan countWidth ctx
    (.product (.storage reads.slot.toCStorageRef) reads.count) reads.active

/-- The slot label is loaded by charged word arithmetic and compared to the real retry count. -/
def selectSlot (reads : RetryReads ctx countWidth) (slot : Nat) :
    Circuit model ctx ctx :=
  (ConstantWord.circuit (model := model) reads.slot slot).seq
    (BitWord.instruction (execution := model) (compareOp reads))

/-- Every stored slot has the real round in one arm and an identity in the inactive arm. -/
def selectedSlot (reads : RetryReads ctx countWidth) (slot : Nat)
    (round : Circuit model ctx ctx) : Circuit model ctx ctx :=
  (selectSlot reads slot).seq (.ifBit (activeInput reads) round (.id ctx))

/-- Public capacity fixes the stored word. The count is read while running each selected slot. -/
def selectedSampling (reads : RetryReads ctx countWidth)
    (capacity : Nat) (slotLabel : Fin capacity → Nat)
    (round : Fin capacity → Circuit model ctx ctx) :
    Circuit model ctx ctx :=
  Circuit.forRange capacity fun slot => selectedSlot reads (slotLabel slot) (round slot)

private def branchCount {Active : Type} : Active ⊕ Unit → Nat
  | .inl _ => 1
  | .inr _ => 0

/-- Count the true branches in the actual returned sampling history. -/
def selectedCount (reads : RetryReads ctx countWidth) :
    (capacity : Nat) → (slotLabel : Fin capacity → Nat) →
    (round : Fin capacity → Circuit model ctx ctx) →
    (selectedSampling reads capacity slotLabel round).Path → Nat
  | 0, _, _, _ => 0
  | capacity + 1, slotLabel, round, path =>
      branchCount path.1.2 +
        selectedCount reads capacity (fun index => slotLabel index.succ)
          (fun index => round index.succ) path.2

private lemma selectedSlot_count_le (reads : RetryReads ctx countWidth) (slot : Nat)
    (round : Circuit model ctx ctx) (event : Resource.Event model) (perRound : Nat)
    (selection : (selectSlot (model := model) reads slot).Path)
    (selected : round.Path ⊕ Unit)
    (selectZero : ResourcePool.count event ((selectSlot reads slot).resourcePool selection) = 0)
    (roundBound : ∀ path, ResourcePool.count event (round.resourcePool path) ≤ perRound) :
    ResourcePool.count event ((selectedSlot reads slot round).resourcePool (selection, selected)) ≤
      branchCount selected * perRound := by
  refine (Circuit.resourcePool_count_seq (selectSlot reads slot)
    (.ifBit (activeInput reads) round (.id ctx)) event (selection, selected)).le.trans ?_
  rw [selectZero, Nat.zero_add]
  cases selected with
  | inl path => exact (roundBound path).trans (by simp [branchCount])
  | inr _ => exact Nat.zero_le _

/-- The native ledger contains only the selected rounds plus the paid comparisons. -/
lemma selectedSampling_event_le
    (reads : RetryReads ctx countWidth) (capacity : Nat)
    (slotLabel : Fin capacity → Nat) (round : Fin capacity → Circuit model ctx ctx)
    (event : Resource.Event model)
    (perRound : Nat)
    (selectZero : ∀ (slot : Fin capacity) path,
      ResourcePool.count event ((selectSlot reads (slotLabel slot)).resourcePool path) = 0)
    (roundBound : ∀ slot path,
      ResourcePool.count event ((round slot).resourcePool path) ≤ perRound)
    (path : (selectedSampling reads capacity slotLabel round).Path) :
    ResourcePool.count event ((selectedSampling reads capacity slotLabel round).resourcePool path) ≤
      selectedCount reads capacity slotLabel round path * perRound := by
  induction capacity with
  | zero =>
    simp [selectedSampling, selectedCount, Circuit.forRange, Circuit.resourcePool,
      Circuit.eventTrace, ResourcePool.ofList]
  | succ capacity ih =>
    let headCode := selectedSlot reads (slotLabel 0) (round 0)
    let tailCode := selectedSampling reads capacity (fun index => slotLabel index.succ)
      (fun index => round index.succ)
    have head := selectedSlot_count_le reads (slotLabel 0) (round 0) event perRound
      path.1.1 path.1.2 (selectZero 0 path.1.1) (roundBound 0)
    have tail := ih (fun index => slotLabel index.succ) (fun index => round index.succ)
      (fun index next => selectZero index.succ next)
      (fun index next => roundBound index.succ next) path.2
    refine (Circuit.resourcePool_count_seq headCode tailCode event path).le.trans ?_
    refine (Nat.add_le_add head tail).trans ?_
    exact (Nat.add_mul _ _ perRound).symm.le

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
