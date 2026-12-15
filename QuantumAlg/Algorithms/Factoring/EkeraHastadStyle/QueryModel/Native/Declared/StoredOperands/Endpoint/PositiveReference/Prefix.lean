/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.First
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Repeat
import all QuantumAlg.Core.Execution.Borrowed.First

/-! # Real first-prefix admission and matching retained result observations -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines.FirstAccepted.Direct

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples LatticeCandidateScan.offsets
  firstCompleted nextCompleted

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

private lemma firstAdvance_admitted {tail : CShape} (borrowed : FirstBorrowedRead tail modulus)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((model N).HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N) :
    ∀ entry, 0 < (((firstCompleted base noQuantum N modulus).execute
      (sourceEnvironment input) Reference state).block entry).mass →
      (entry.1.read (retryBankModulus base noQuantum N modulus)).toNat = N := by
  have noBorrowed : base.borrowedQuantumWires = [] := by
    have included := base.borrowedQuantumWires_sublist
    rw [noQuantum] at included
    exact List.sublist_nil.mp included
  exact firstBorrowed_admitted_of_execution (firstCompleted base noQuantum N modulus)
    (sourceEnvironment input) noBorrowed borrowed (firstBorrowed_retry noQuantum N borrowed)
    (fun word => word.toNat = N) state admitted

private lemma firstAdvance_aligned {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (observe : Factor N → ℂ) (row col : Reference.Index) :
    let advanced := (firstCompleted base noQuantum N modulus).execute (sourceEnvironment input)
      Reference state
    ExecutionState.referenceFiberSum advanced
        (fun entry _ => observe (resultRead base noQuantum N entry.1)) row col =
      ExecutionState.referenceFiberSum advanced
        (fun entry _ => observe (selectedRead base noQuantum N entry.1)) row col := by
  have actual := firstCompleted_reads_reference base noQuantum N modulus input state normalized
    admitted observe row col
  exact actual.1.trans actual.2.symm

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
