/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.PositiveReference.Tail
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.First.Moment
import all QuantumAlg.Core.Execution.Borrowed.First

/-! # Joint reference observation of the actual positive completed schedule -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines.FirstAccepted.Direct

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples LatticeCandidateScan.offsets
  firstCompleted nextCompleted

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

/-- The complete positive schedule observes the original factor moment and reference. -/
private lemma storedPositive_reference {tail : CShape} (borrowed : FirstBorrowedRead tail modulus)
    (laterCount : Nat) {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (weight : Factor N → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((completedPositiveRun base noQuantum N modulus laterCount).code.execute
        (sourceEnvironment input) Reference state)
      (fun entry _ => weight (resultRead base noQuantum N entry.1)) left right =
    ExecutionState.referenceFiberSum state
      (fun _ _ => ∑ selected : Factor N,
        ((Optional.Distribution.selectedDistribution (firstSuccessDistribution N input)
          (laterCount + 1) selected).toReal : ℂ) * weight selected) left right := by
  let distribution := firstSuccessDistribution N input
  let first := firstCompleted base noQuantum N modulus
  let laterCode := Circuit.forRange laterCount (fun _ => nextCompleted base noQuantum N modulus)
  let environment := sourceEnvironment input
  let laterWeight := fun value => Optional.Distribution.moment distribution laterCount value weight
  have later := firstAdvance_tail_reference base noQuantum N modulus input borrowed laterCount
    state normalized admitted weight left right
  have earlier := (firstCompleted_reads_reference base noQuantum N modulus input state normalized
    admitted laterWeight left right).2
  refine (Circuit.referenceFiberSum_execute_seq first laterCode environment state
    (fun store => weight (resultRead base noQuantum N store)) left right).trans
    (later.trans (earlier.trans ?_))
  exact congrArg (fun scalar : ℂ =>
    ExecutionState.referenceFiberSum state (fun _ _ => scalar) left right)
    (firstBatch_moment N input laterCount weight)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
