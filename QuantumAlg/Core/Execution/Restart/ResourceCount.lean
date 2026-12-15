/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Range

/-! # Native event counts along the actual accepted and pending retry paths -/

namespace QuantumAlg.Circuit

noncomputable section

open Execution

variable {model : ExecutionModel} {initial live final : RuntimeCtx model.kind}
  (accepted : CInputRef live .bit) (paid : Circuit model live live)

private lemma retry_ifBit_count_le (event : Resource.Event model) (limit : Nat)
    (bound : ∀ path, ResourcePool.count event (paid.resourcePool path) ≤ limit)
    (path : (Circuit.ifBit accepted (.id live) paid).Path) :
    ResourcePool.count event ((Circuit.ifBit accepted (.id live) paid).resourcePool path) ≤
      limit := by
  change Unit ⊕ paid.Path at path
  cases path with
  | inl acceptedPath => exact Nat.zero_le _
  | inr paidPath => exact bound paidPath

private lemma repeated_count_le (event : Resource.Event model) (body : Circuit model live live)
    (limit : Nat) (bound : ∀ path, ResourcePool.count event (body.resourcePool path) ≤ limit)
    (count : Nat) (path : (Circuit.forRange count (fun _ => body)).Path) :
    ResourcePool.count event ((Circuit.forRange count (fun _ => body)).resourcePool path) ≤
      count * limit := by
  induction count with
  | zero => simp [Circuit.forRange, Circuit.resourcePool, Circuit.eventTrace]
  | succ count ih =>
    have serial := Circuit.resourcePool_count_seq body
      (Circuit.forRange count (fun _ => body)) event path
    exact serial.le.trans ((Nat.add_le_add (bound path.1) (ih path.2)).trans_eq
      (by rw [Nat.succ_mul, Nat.add_comm]))

variable (first : Circuit model initial live) (terminal : Circuit model live final)
  (laterCount : Nat)

private abbrev repeatPending :=
  Circuit.forRange laterCount (fun _ => Circuit.ifBit accepted (.id live) paid)

/-- Budget the original initializer, fixed conditional loop and its final output path. -/
private lemma positive_retry_count_le (event : Resource.Event model)
    (firstLimit paidLimit terminalLimit : Nat)
    (firstBound : ∀ path, ResourcePool.count event (first.resourcePool path) ≤ firstLimit)
    (paidBound : ∀ path, ResourcePool.count event (paid.resourcePool path) ≤ paidLimit)
    (terminalBound : ∀ path, ResourcePool.count event (terminal.resourcePool path) ≤ terminalLimit)
    (path : ((first.seq (repeatPending accepted paid laterCount)).seq terminal).Path) :
    ResourcePool.count event
      (((first.seq (repeatPending accepted paid laterCount)).seq terminal).resourcePool path) ≤
      (firstLimit + laterCount * paidLimit) + terminalLimit := by
  let laterSequence : Circuit model live live := repeatPending accepted paid laterCount
  have later := repeated_count_le event (Circuit.ifBit accepted (.id live) paid) paidLimit
    (retry_ifBit_count_le accepted paid event paidLimit paidBound) laterCount path.1.2
  have tried := (Circuit.resourcePool_count_seq first laterSequence event path.1).le.trans
    (Nat.add_le_add (firstBound path.1.1) later)
  exact (Circuit.resourcePool_count_seq (first.seq laterSequence) terminal event path).le.trans
    (Nat.add_le_add tried (terminalBound path.2))


private lemma pending_count_exact (event : Resource.Event model) (units : Nat)
    (cost : ∀ path, ResourcePool.count event (paid.resourcePool path) = units)
    (path : (repeatPending accepted paid laterCount).Path) :
    ∃ used ≤ laterCount, ResourcePool.count event
      ((repeatPending accepted paid laterCount).resourcePool path) = used * units := by
  induction laterCount with
  | zero => exact ⟨0, le_rfl, (Nat.zero_mul units).symm⟩
  | succ n ih =>
    let step := Circuit.ifBit accepted (.id live) paid
    obtain ⟨used, le, tail⟩ := ih path.2
    have joined := Circuit.resourcePool_count_seq step (repeatPending accepted paid n) event path
    have branch : ResourcePool.count event (step.resourcePool path.1) = 0 ∨
        ResourcePool.count event (step.resourcePool path.1) = units := by
      generalize path.1 = entry
      change Unit ⊕ paid.Path at entry
      cases entry with
      | inl skip => exact Or.inl rfl
      | inr attempt => exact Or.inr (cost attempt)
    rcases branch with skip | attempt
    · exact ⟨used, Nat.le_succ_of_le le, joined.trans
        ((congrArg₂ Nat.add skip tail).trans (Nat.zero_add _))⟩
    · exact ⟨used + 1, Nat.succ_le_succ le, joined.trans
        ((congrArg₂ Nat.add attempt tail).trans
          ((Nat.add_comm units (used * units)).trans (Nat.succ_mul used units).symm))⟩

/-- Each retry either contributes the complete fixed charge or skips the paid circuit. -/
lemma positive_retry_count_exact (event : Resource.Event model)
    (start units finish : Nat)
    (initialCost : ∀ path, ResourcePool.count event (first.resourcePool path) = start)
    (retryCost : ∀ path, ResourcePool.count event (paid.resourcePool path) = units)
    (finalCost : ∀ path, ResourcePool.count event (terminal.resourcePool path) = finish)
    (path : ((first.seq (repeatPending accepted paid laterCount)).seq terminal).Path) :
    ∃ used ≤ laterCount, ResourcePool.count event
      (((first.seq (repeatPending accepted paid laterCount)).seq terminal).resourcePool path) =
        start + used * units + finish := by
  let later := repeatPending accepted paid laterCount
  obtain ⟨used, le, count⟩ := pending_count_exact accepted paid laterCount event units
    retryCost path.1.2
  have tried := (Circuit.resourcePool_count_seq first later event path.1).trans
    (congrArg₂ Nat.add (initialCost _) count)
  exact ⟨used, le, (Circuit.resourcePool_count_seq (first.seq later) terminal event path).trans
    (congrArg₂ Nat.add tried (finalCost _))⟩

end

end QuantumAlg.Circuit
