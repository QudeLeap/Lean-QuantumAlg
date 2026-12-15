/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Probability
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.State.Admitted
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.State.Specification

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.State.Sealed
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.State.Readout

/-! # Exact mixed-state readout for the completed positive borrowed-input run -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples LatticeCandidateScan.offsets

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

private lemma sealedPositive_promise (input : Input N) (laterCount : Nat)
    {Reference : Register}
    (original : OracleInput (model N).classicalOracles (borrowedContext base N) Reference)
    (admitted : ∀ entry, 0 < (original.state.block entry).mass →
      (entry.1.read (borrowedModulus base N)).toNat = N)
    (value : Factor N) :
    let initial := borrowedContext base N
    let empty := borrowedContext_empty base noQuantum N
    let actual := sealedPositive base noQuantum N laterCount
    (StatePromise.mixed
      (Retry.Finite.Cleanup.stateTarget initial empty N original.caller)
      (Retry.Finite.Cleanup.stateTarget_normalized initial empty N original.caller)).Holds
      ((ExecutionState.mapClassical
        (actual.finalState (sourceEnvironment input) Reference original.state)
        actual.output.eval).block value) := by
  let initial := borrowedContext base N
  let empty := borrowedContext_empty base noQuantum N
  let actual := sealedPositive base noQuantum N laterCount
  let seed := (Retry.context initial empty N).quantumLayout.zeroLabel
  let distribution := Retry.Finite.AllKeys.sourceDistribution input (laterCount + 1)
  let completed := completedPositiveRun initial empty N (borrowedModulus base N) laterCount
  have physical : AdmittedEntryLaw completed (sourceEnvironment input) original seed value
      (distribution value).toReal :=
    completedAdmittedEntryLaw base noQuantum N input laterCount original admitted value
  have law : AdmittedEntryLaw actual (sourceEnvironment input) original seed value
      (distribution value).toReal :=
    Eq.mpr (congrArg
      (fun run => AdmittedEntryLaw run (sourceEnvironment input) original seed value
        (distribution value).toReal)
      (sealedPositive_def base noQuantum N laterCount)) physical
  exact admitted_readout_of_entries actual (sourceEnvironment input) original seed value
    (distribution value).toReal law
end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
