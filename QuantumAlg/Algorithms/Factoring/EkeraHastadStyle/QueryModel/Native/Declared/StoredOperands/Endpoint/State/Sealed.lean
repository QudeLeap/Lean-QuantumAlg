/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint

/-! # Sealed identity of the same completed positive borrowed-input run -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples LatticeCandidateScan.offsets

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

-- Keep kernel conversion from expanding the complete run when checking state equalities.
private opaque sealedPositiveCertificate (laterCount : Nat) :
    { run : AlgorithmRun (model N) (borrowedContext base N)
      (Retry.context (borrowedContext base N) (borrowedContext_empty base noQuantum N) N)
      (LatticeBatchRecoveryOutput.OutputShape N) //
      run = completedPositiveRun (borrowedContext base N)
        (borrowedContext_empty base noQuantum N) N (borrowedModulus base N) laterCount } :=
  ⟨_, rfl⟩

@[no_expose] private def sealedPositive (laterCount : Nat) :
    AlgorithmRun (model N) (borrowedContext base N)
      (Retry.context (borrowedContext base N) (borrowedContext_empty base noQuantum N) N)
      (LatticeBatchRecoveryOutput.OutputShape N) :=
  (sealedPositiveCertificate base noQuantum N laterCount).val

private lemma sealedPositive_def (laterCount : Nat) :
    sealedPositive base noQuantum N laterCount =
      completedPositiveRun (borrowedContext base N) (borrowedContext_empty base noQuantum N)
        N (borrowedModulus base N) laterCount :=
  (sealedPositiveCertificate base noQuantum N laterCount).property

attribute [irreducible] sealedPositive

private lemma sealedPositive_code (laterCount : Nat) :
    (sealedPositive base noQuantum N laterCount).code =
      (completedPositiveRun (borrowedContext base N) (borrowedContext_empty base noQuantum N)
        N (borrowedModulus base N) laterCount).code := by
  rw [sealedPositive_def]

private lemma sealedPositive_output (laterCount : Nat) :
    (sealedPositive base noQuantum N laterCount).output =
      (completedPositiveRun (borrowedContext base N) (borrowedContext_empty base noQuantum N)
        N (borrowedModulus base N) laterCount).output := by
  rw [sealedPositive_def]

private lemma borrowedRun_succ (laterCount : Nat) :
    borrowedRun base noQuantum N (laterCount + 1) =
      completedPositiveRun (borrowedContext base N) (borrowedContext_empty base noQuantum N)
        N (borrowedModulus base N) laterCount := rfl

private lemma sealedPositive_readout_eq (input : Input N) (laterCount : Nat)
    {Reference : Register}
    (original : OracleInput (model N).classicalOracles (borrowedContext base N) Reference)
    (value : (LatticeBatchRecoveryOutput.OutputShape N).Value) :
    let sealed := sealedPositive base noQuantum N laterCount
    let actual := borrowedRun base noQuantum N (laterCount + 1)
    (ExecutionState.mapClassical
      (sealed.finalState (sourceEnvironment input) Reference original.state)
      sealed.output.eval).block value =
    (ExecutionState.mapClassical
      (actual.finalState (sourceEnvironment input) Reference original.state)
      actual.output.eval).block value := by
  let OutputRun := AlgorithmRun (model N) (borrowedContext base N)
    (Retry.context (borrowedContext base N) (borrowedContext_empty base noQuantum N) N)
    (LatticeBatchRecoveryOutput.OutputShape N)
  let readout := fun run : OutputRun =>
    (ExecutionState.mapClassical
      (run.finalState (sourceEnvironment input) Reference original.state)
      run.output.eval).block value
  exact congrArg readout ((sealedPositive_def base noQuantum N laterCount).trans
    (borrowedRun_succ base noQuantum N laterCount).symm)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
