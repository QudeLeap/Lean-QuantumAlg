/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.State.Positive

/-!
# Complete caller restoration and zero-bank/reference readout

Each actual attempt ends in the original terminal reset. The complete
chronological source law then identifies the joint readout of the same physical
bank and external reference for each supported final optional factor.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples LatticeCandidateScan.offsets

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

/-- The original final-state requirement holds at the actual zero and positive counts. -/
lemma borrowedRun_stateRequirement_holds (input : Input N) (count : Nat)
    {Reference : Register}
    (original : OracleInput (model N).classicalOracles (borrowedContext base N) Reference)
    (admitted : count ≠ 0 → ∀ entry, 0 < (original.state.block entry).mass →
      (entry.1.read (borrowedModulus base N)).toNat = N) :
    (Retry.Finite.Cleanup.stateRequirement (borrowedContext base N)
      (borrowedContext_empty base noQuantum N) N count).Holds original.caller
      ((borrowedRun base noQuantum N count).finalState (sourceEnvironment input)
        Reference original.state) := by
  cases count with
  | zero =>
    exact Retry.Finite.zeroAlgorithm_stateRequirement_holds
      (environment := sourceEnvironment input) (borrowedContext base N)
      (borrowedContext_empty base noQuantum N) N original
  | succ laterCount =>
    let inputCtx := borrowedContext base N
    let empty := borrowedContext_empty base noQuantum N
    let outputCtx := Retry.context inputCtx empty N
    let actual := borrowedRun base noQuantum N (laterCount + 1)
    intro value
    let state := (ExecutionState.mapClassical
      (actual.finalState (sourceEnvironment input) Reference original.state)
      actual.output.eval).block value
    exact StatePromise.mixed_fullSelection outputCtx.quantumLayout Reference
      (Retry.Finite.Cleanup.stateTarget inputCtx empty N original.caller)
      (Retry.Finite.Cleanup.stateTarget_normalized inputCtx empty N original.caller) state
      (borrowedPositive_promise base noQuantum N input laterCount original
        (admitted (Nat.succ_ne_zero _)) value)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
