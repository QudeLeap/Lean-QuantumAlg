/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.State.Sealed.Promise

/-! # The original full-state promise after the actual borrowed-modulus execution -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples LatticeCandidateScan.offsets

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

/-- The original joint promise at each output of the actual positive run. -/
private lemma borrowedPositive_promise (input : Input N) (laterCount : Nat)
    {Reference : Register}
    (original : OracleInput (model N).classicalOracles (borrowedContext base N) Reference)
    (admitted : ∀ entry, 0 < (original.state.block entry).mass →
      (entry.1.read (borrowedModulus base N)).toNat = N)
    (value : Factor N) :
    let initial := borrowedContext base N
    let empty := borrowedContext_empty base noQuantum N
    let actual := borrowedRun base noQuantum N (laterCount + 1)
    (StatePromise.mixed
      (Retry.Finite.Cleanup.stateTarget initial empty N original.caller)
      (Retry.Finite.Cleanup.stateTarget_normalized initial empty N original.caller)).Holds
      ((ExecutionState.mapClassical
        (actual.finalState (sourceEnvironment input) Reference original.state)
        actual.output.eval).block value) := by
  dsimp only
  exact (sealedPositive_readout_eq base noQuantum N input laterCount original value) ▸
    (sealedPositive_promise base noQuantum N input laterCount original admitted value)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
