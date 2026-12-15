/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Transition
import all QuantumAlg.Core.Execution.Borrowed.First

/-!
# The original borrowed modulus below the actual retained retry bank

Every retained result and owned bank passes the original storage role unchanged.
The existing complete borrowed-restoration theorem then preserves legality on
every positive same-context retry record.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

private lemma completed_noBorrowedQuantum (base : RuntimeCtx .quantum)
    (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) :
    (Retry.context base noQuantum N).borrowedQuantumWires = [] := by
  have empty : base.borrowedQuantumWires = [] := by
    have included := base.borrowedQuantumWires_sublist
    rw [noQuantum] at included
    exact List.sublist_nil.mp included
  exact (firstCompleted base noQuantum N modulus).borrowedQuantumWires_preserved.trans empty

private lemma firstBorrowed_slots {ctx : RuntimeCtx .quantum} {shape tail : CShape}
    {input : CInputRef ctx shape} (first : FirstBorrowedRead tail input) (width count : Nat) :
    FirstBorrowedRead tail (Native.Batch.Slots.slotsInput width input count) := by
  induction count with
  | zero => exact first
  | succ count ih => exact firstBorrowed_retain ih _ _ _

private lemma firstBorrowed_bank {ctx : RuntimeCtx .quantum} {shape tail : CShape}
    {input : CInputRef ctx shape} (first : FirstBorrowedRead tail input)
    (noQuantum : ctx.quantumWires = []) (N : Nat) :
    FirstBorrowedRead tail (Native.liftInput ctx noQuantum N input) := by
  have placed : FirstBorrowedRead tail (Native.bankInput ctx noQuantum N input) :=
    firstBorrowed_ownedLayout first ctx.canonicalFreshKey (Native.layout N)
      ctx.canonicalFreshKey_fresh (Native.allocationDisjoint ctx noQuantum N)
  exact firstBorrowed_retain (firstBorrowed_measurements placed (measurementBits N)) _ _ _

private lemma firstBorrowed_retry {base : RuntimeCtx .quantum} {tail : CShape}
    (noQuantum : base.quantumWires = []) (N : Nat)
    {input : CInputRef base (.unsignedWord (arithmeticBits N + 1))}
    (first : FirstBorrowedRead tail input) :
    FirstBorrowedRead tail (retryBankModulus base noQuantum N input) := by
  let caller := Retry.callerContext base N
  have afterRetry : FirstBorrowedRead tail (retryModulus base N input) :=
    firstBorrowed_retain (firstBorrowed_retain (firstBorrowed_retain first _ _ _) _ _ _) _ _ _
  have afterSource : FirstBorrowedRead tail
      (retainedModulus caller N (retryModulus base N input)) :=
    firstBorrowed_retain (firstBorrowed_retain afterRetry _ _ _) _ _ _
  have fixed : FirstBorrowedRead tail (storageModulus caller N (retryModulus base N input)) :=
    firstBorrowed_retain (firstBorrowed_slots afterSource (measurementBits N) 16) _ _ _
  exact firstBorrowed_bank fixed
    (Batch.storage_empty caller (Retry.caller_empty base noQuantum N) N) N

private lemma firstBorrowed_head (base : RuntimeCtx .quantum) (N : Nat) :
    FirstBorrowedRead base.borrowedClassicalShape (borrowedModulus base N) :=
  ⟨⟨_, rfl, rfl⟩, rfl, fun _ => rfl⟩

/-- Every actual same-bank retry preserves admission of the original borrowed modulus. -/
lemma nextCompleted_admitted (base : RuntimeCtx .quantum)
    (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) {tail : CShape}
    (first : FirstBorrowedRead tail modulus) (input : Input N)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Retry.context base noQuantum N) Reference ((model N).HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (retryBankModulus base noQuantum N modulus)).toNat = N) :
    ∀ entry, 0 < (((nextCompleted base noQuantum N modulus).execute
      (sourceEnvironment input) Reference state).block entry).mass →
      (entry.1.read (retryBankModulus base noQuantum N modulus)).toNat = N := by
  have bank := firstBorrowed_retry noQuantum N first
  exact firstBorrowed_admitted_of_execution (nextCompleted base noQuantum N modulus)
    (sourceEnvironment input) (completed_noBorrowedQuantum base noQuantum N modulus)
    bank bank (fun word => word.toNat = N) state supported

/-- The first completed actual run transports admission into the beginning of the retry range. -/
lemma firstCompleted_admitted (base : RuntimeCtx .quantum)
    (noQuantum : base.quantumWires = []) (N : Nat) (input : Input N)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (borrowedContext base N) Reference ((model N).HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (borrowedModulus base N)).toNat = N) :
    let code := firstCompleted (borrowedContext base N) (borrowedContext_empty base noQuantum N)
      N (borrowedModulus base N)
    ∀ entry, 0 < ((code.execute (sourceEnvironment input) Reference state).block entry).mass →
      (entry.1.read (retryBankModulus (borrowedContext base N)
        (borrowedContext_empty base noQuantum N) N (borrowedModulus base N))).toNat = N := by
  let ctx := borrowedContext base N
  let empty := borrowedContext_empty base noQuantum N
  let modulus := borrowedModulus base N
  let code := firstCompleted ctx empty N modulus
  have noBorrowed : ctx.borrowedQuantumWires = [] := by
    have included := ctx.borrowedQuantumWires_sublist
    rw [empty] at included
    exact List.sublist_nil.mp included
  have before := firstBorrowed_head base N
  have after := firstBorrowed_retry (base := ctx) empty N before
  exact firstBorrowed_admitted_of_execution code (sourceEnvironment input) noBorrowed
    before after (fun word => word.toNat = N) state supported

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
