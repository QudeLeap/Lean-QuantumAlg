/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Transition

/-!
# Original caller keys remain separate from all actual persistent writes

The initial bank uses the original five retained heads. The same disjoint
keys persist when the bank is prepared at the public width.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine

open Execution ClassicalRoutines CapacityRound

noncomputable section

private lemma underOwnedLayout_keys {ctx : RuntimeCtx .quantum} {shape : CShape}
    (input : CInputRef ctx shape) (key : StorageKey) {count : Nat}
    (layout : QuantumLayout count) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx) :
    (input.underOwnedLayout key layout fresh disjoint).storageKeys = input.storageKeys := by
  induction input with
  | storage ref => rfl
  | product left right leftIH rightIH =>
    exact congrArg₂ List.append leftIH rightIH
  | fixedVector entries ih =>
    change (List.ofFn (fun index =>
      ((entries index).underOwnedLayout key layout fresh disjoint).storageKeys)).flatten =
      (List.ofFn (fun index => (entries index).storageKeys)).flatten
    exact congrArg (fun keys => (List.ofFn keys).flatten) (funext ih)
  | first input ih => exact ih
  | second input ih => exact ih
  | vectorGet input index ih => exact ih
  | bitsGet input index ih => exact ih
  | wordBitGet input index ih => exact ih

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])

private lemma persistent_read_keys (n : Nat) {shape : CShape} (input : CInputRef base shape) :
    (liftStorageInput base n input).storageKeys = input.storageKeys := by
  simp only [liftStorageInput, CInputRef.storageKeys_underRetained]

private lemma bank_read_keys (n : Nat) {shape : CShape} (input : CInputRef base shape) :
    (liftBankInput base noQuantum n input).storageKeys = input.storageKeys :=
  (underOwnedLayout_keys (liftStorageInput base n input)
    (Persistent.context base n).canonicalFreshKey (layout n)
    (Persistent.context base n).canonicalFreshKey_fresh
    (allocationDisjoint (Persistent.context base n)
      (Initialized.noQuantumStorage base noQuantum n) n)).trans (persistent_read_keys base n input)

private lemma retained_destination_free (n : Nat) {shape : CShape} (input : CInputRef base shape)
    (key : StorageKey) (retained : key ∈ Persistent.retainedKeys base n) :
    key ∉ input.storageKeys := by
  have unique : (Persistent.context base n).keys.Nodup := (Persistent.context base n).keysNodup
  rw [Persistent.context_keys] at unique
  exact fun conflict => (List.disjoint_left.mp (List.disjoint_of_nodup_append unique))
    retained (CInputRef.storageKeys_subset_context input conflict)

private lemma refsAt_frame (n width : Nat) (same : modulusBits n = width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) :
    FeedbackFrame (liftBankInput base noQuantum n modulus) (refsAt base noQuantum n width same) :=
  by
    subst width
    have free (index : Fin 5) :
        (Persistent.retainedKeys base n).get index ∉ modulus.storageKeys :=
      retained_destination_free base n modulus _ (List.get_mem _ _)
    have different (left right : Fin 5) (unequal : left ≠ right) :
        (Persistent.retainedKeys base n).get left ≠ (Persistent.retainedKeys base n).get right :=
      Persistent.retainedKeys_ne base n left right unequal
    constructor
    · rw [bank_read_keys]
      exact free 4
    · intro conflict
      change (Persistent.resultRef base n).key ∈
        [(Persistent.acceptedRef base n).key, (Persistent.selectedRef base n).key] at conflict
      rcases List.mem_cons.mp conflict with accepted | selected
      · exact different 4 2 (by decide) accepted
      · exact different 4 1 (by decide) (List.mem_singleton.mp selected)
    · rw [bank_read_keys]
      exact free 2
    · rw [bank_read_keys]
      exact free 1
    · rw [bank_read_keys]
      exact free 3
    · exact ⟨different 2 1 (by decide), different 2 3 (by decide), different 1 3 (by decide)⟩

/-- The real initialized persistent bank meets the exact feedback placement requirements. -/
lemma ready_frame (width : Nat) (modulus : CInputRef base (.unsignedWord (width + 1))) :
    FeedbackFrame (liftInput base noQuantum width modulus) (refs base noQuantum width) :=
  refsAt_frame base noQuantum (geometry width) width (CapacityZero.geometry_width width) modulus

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine
