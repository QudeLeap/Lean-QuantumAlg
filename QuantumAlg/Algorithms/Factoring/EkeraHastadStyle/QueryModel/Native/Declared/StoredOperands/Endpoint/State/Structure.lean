/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.Bank
import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation
import all QuantumAlg.Core.Execution.State.Readout
import all QuantumAlg.Core.Algorithm.AlgorithmRun.Borrowed.NoQuantum

/-! # Physical zero-bank reset and complete borrowed restoration of the actual endpoint -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples LatticeCandidateScan.offsets

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

private lemma firstCompleted_seeded {environment : (model N).Environment}
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((model N).HiddenState × History)) :
    BasisSeeded.Holds (Retry.context base noQuantum N).quantumLayout.zeroLabel
      ((firstCompleted base noQuantum N modulus).execute environment Reference state) := by
  let earlier := (firstSelected base noQuantum N modulus).seq (Retry.pack base noQuantum N)
  let reset := finalReset base noQuantum N
  apply BasisSeeded.seq earlier reset environment
  exact Retry.Finite.Cleanup.reset_seeded base noQuantum N
    (earlier.execute environment Reference state)

private lemma nextCompleted_seeded {environment : (model N).Environment}
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Retry.context base noQuantum N) Reference ((model N).HiddenState × History)) :
    BasisSeeded.Holds (Retry.context base noQuantum N).quantumLayout.zeroLabel
      ((nextCompleted base noQuantum N modulus).execute environment Reference state) := by
  let earlier := (nextSelected base noQuantum N modulus).seq (Retry.pack base noQuantum N)
  let reset := finalReset base noQuantum N
  apply BasisSeeded.seq earlier reset environment
  exact Retry.Finite.Cleanup.reset_seeded base noQuantum N
    (earlier.execute environment Reference state)

private lemma laterCompleted_seeded {environment : (model N).Environment}
    (count : Nat) {Reference : Register} {History : Type} [Fintype History]
    (state : State (Retry.context base noQuantum N) Reference ((model N).HiddenState × History))
    (incoming : BasisSeeded.Holds (Retry.context base noQuantum N).quantumLayout.zeroLabel state) :
    BasisSeeded.Holds (Retry.context base noQuantum N).quantumLayout.zeroLabel
      ((Circuit.forRange count (fun _ => nextCompleted base noQuantum N modulus)).execute
        environment Reference state) := by
  induction count generalizing History with
  | zero =>
    change BasisSeeded.Holds (Retry.context base noQuantum N).quantumLayout.zeroLabel
      ((Circuit.id (model := model N) (Retry.context base noQuantum N)).execute environment
        Reference state)
    rw [Circuit.execute_id_mapClassical (model := model N)]
    have sameHistory :
        state.mapHistory (fun history => (history.1, (history.2, ()))) =
          state.mapClassical (fun entry => (entry.1, (entry.2.1, (entry.2.2, ())))) := by
      unfold State.mapHistory
      exact ExecutionState.executionState_mapClassical_congr_decision
        state _ _ (fun _ => rfl) _ _
    rw [← sameHistory]
    exact BasisSeeded.mapHistory _ state incoming _
  | succ count ih =>
    let head := nextCompleted base noQuantum N modulus
    let tail := Circuit.forRange count fun _ => head
    have advance := nextCompleted_seeded (environment := environment) base noQuantum N modulus state
    have rest := ih (head.execute environment Reference state) advance
    exact BasisSeeded.seq head tail environment _ state rest

private lemma completedPositive_seeded {environment : (model N).Environment}
    (count : Nat) {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((model N).HiddenState × History)) :
    BasisSeeded.Holds (Retry.context base noQuantum N).quantumLayout.zeroLabel
      ((completedPositiveRun base noQuantum N modulus count).code.execute
        environment Reference state) := by
  let first := firstCompleted base noQuantum N modulus
  let tail := Circuit.forRange count fun _ => nextCompleted base noQuantum N modulus
  have firstSeed := firstCompleted_seeded (environment := environment)
    base noQuantum N modulus state
  have later := laterCompleted_seeded (environment := environment) base noQuantum N modulus count
    (first.execute environment Reference state) firstSeed
  exact BasisSeeded.seq first tail environment _ state later

/-- At every count the actual full execution restores all borrowed roles together with reference. -/
lemma borrowedRun_restoresBorrowed (count : Nat) (environment : (model N).Environment)
    {Reference : Register}
    (original : OracleInput (model N).classicalOracles (borrowedContext base N) Reference) :
    (borrowedRun base noQuantum N count).RestoresBorrowed environment original := by
  have empty : (borrowedContext base N).borrowedQuantumWires = [] := by
    have subset := (borrowedContext base N).borrowedQuantumWires_sublist
    rw [borrowedContext_empty base noQuantum N] at subset
    exact List.sublist_nil.mp subset
  exact (borrowedRun base noQuantum N count).restoresBorrowed_of_noBorrowedQuantum
    (environment := environment) empty original


end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
