/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Probability
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.State.Joint

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.State.Readout
import all QuantumAlg.Core.Execution.Borrowed.First

/-! # The joint entry law of the real completed positive run on an admitted caller -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples LatticeCandidateScan.offsets

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

private lemma completedAdmittedEntryLaw (input : Input N) (laterCount : Nat)
    {Reference : Register}
    (original : OracleInput (model N).classicalOracles (borrowedContext base N) Reference)
    (admitted : ∀ entry, 0 < (original.state.block entry).mass →
      (entry.1.read (borrowedModulus base N)).toNat = N)
    (value : Factor N) :
    let initial := borrowedContext base N
    let empty := borrowedContext_empty base noQuantum N
    let completed := completedPositiveRun initial empty N (borrowedModulus base N) laterCount
    let seed := (Retry.context initial empty N).quantumLayout.zeroLabel
    let distribution := Retry.Finite.AllKeys.sourceDistribution input (laterCount + 1)
    AdmittedEntryLaw completed (sourceEnvironment input) original seed value
      (distribution value).toReal := by
  let initial := borrowedContext base N
  let empty := borrowedContext_empty base noQuantum N
  let entered : State initial Reference ((model N).HiddenState × Store initial) :=
    original.state.mapClassical (fun entry => (entry.1, (entry.2, entry.1)))
  have normalized : entered.IsNormalized :=
    original.state.mapClassical_normalized original.normalized
      (fun entry => (entry.1, (entry.2, entry.1)))
  have supported : ∀ entry, 0 < (entered.block entry).mass →
      (entry.1.read (borrowedModulus base N)).toNat = N :=
    enteredBorrowed_admitted base N original admitted
  change JointEntryLaw (completedPositiveRun initial empty N (borrowedModulus base N) laterCount)
    (sourceEnvironment input) entered (Retry.context initial empty N).quantumLayout.zeroLabel value
    (Retry.Finite.AllKeys.sourceDistribution input (laterCount + 1) value).toReal
  exact completedPositive_joint_entry initial empty N (borrowedModulus base N) input
    (firstBorrowed_head base N) laterCount (Reference := Reference) (History := Store initial)
    entered normalized supported value

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
