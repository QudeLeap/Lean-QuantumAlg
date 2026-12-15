/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Specification
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.State
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.QuantumTime
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Size

/-!
# Actual complete finite EH contract with a borrowed source modulus

The original declared oracle and independent batch law determine success.
The executable takes only capacities and a count, and uses the real borrowed
input word. The source input proof certifies the intended oracle, while a local
support condition certifies the supplied value when a batch is requested.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

private abbrev resultContext (count : Nat) : RuntimeCtx .quantum :=
  Retry.Finite.context (borrowedContext base N) (borrowedContext_empty base noQuantum N) N count

/-- The actual original-bank algorithm at a fixed natural batch count. -/
def borrowedAlgorithm (count : Nat) :
    Algorithm (model N) (borrowedContext base N) (resultContext base noQuantum N count)
      (LatticeBatchRecoveryOutput.OutputShape N) where
  run := borrowedRun base noQuantum N count

/-- Independent original source law, actual local admission and native bounds. -/
def borrowedProblem (count : Nat) :
    Problem (model N) (borrowedContext base N) (resultContext base noQuantum N count)
      (LatticeBatchRecoveryOutput.OutputShape N) where
  Witness := PLift (Input N)
  valid := fun environment witness _ => environment = sourceEnvironment witness.down
  initialization := fun _ _ state => count ≠ 0 → admitsModulus base N state
  accepts := fun _ _ _ output => output ∈ Retry.Finite.AllKeys.accepts N
  successLB := fun _ witness => ⟨1 - Retry.Finite.AllKeys.sourceFailure witness.down ^ count,
    tsub_le_self⟩
  states := fun _ _ =>
    [Retry.Finite.Cleanup.stateRequirement (borrowedContext base N)
      (borrowedContext_empty base noQuantum N) N count]
  resources :=
    { events := completedEventBudget N count
      resident := Retry.Finite.additionalSpace N count + (borrowedContext base N).residentSpace
      auxiliary := Retry.Finite.additionalSpace N count + (borrowedContext base N).auxiliarySpace
      codeSize := completedSizeLimit N count }
  quantumTimeLimit := completedQuantumTimeLimit N count

/-- Success, final state, restoration and all path ledgers use the sole actual execution. -/
lemma borrowedAlgorithm_solves (count : Nat) :
    Algorithm.Solves (borrowedAlgorithm base noQuantum N count)
      (borrowedProblem base noQuantum N count) := by
  constructor
  · intro environment witness Reference original valid initialized
    have source : environment = sourceEnvironment witness.down := valid
    subst environment
    exact (borrowedRun_success base noQuantum N witness.down count original initialized).ge
  · intro environment witness Reference original valid initialized requirement present
    have source : environment = sourceEnvironment witness.down := valid
    subst environment
    have same : requirement = Retry.Finite.Cleanup.stateRequirement (borrowedContext base N)
        (borrowedContext_empty base noQuantum N) N count := List.mem_singleton.mp present
    subst requirement
    exact borrowedRun_stateRequirement_holds base noQuantum N witness.down count original
      (fun nonzero => admitsModulus_of_local base N original (initialized nonzero))
  · intro environment _witness Reference original _valid _initialized
    exact borrowedRun_restoresBorrowed base noQuantum N count environment original
  · intro _environment witness _Reference _original _valid _initialized path _supported
    exact borrowedRun_pool_le base noQuantum N witness.down count path
  · intro _environment witness _Reference _original _valid _initialized path _supported
    exact borrowedRun_resident_le base noQuantum N witness.down count path
  · intro _environment witness _Reference _original _valid _initialized path _supported
    exact borrowedRun_auxiliary_le base noQuantum N witness.down count path
  · intro _environment witness _Reference _original _valid _initialized path _supported
    exact borrowedRun_quantumTime_le base noQuantum N witness.down count path
  · exact borrowedRun_size_le base noQuantum N count

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
