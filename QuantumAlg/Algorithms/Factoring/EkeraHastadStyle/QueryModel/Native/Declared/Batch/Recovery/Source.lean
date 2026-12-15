/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Recovery.Input
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Source.Recovery
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program
import all QuantumAlg.Core.Execution.Classical.Support

/-! # Decode the original packed factor from the stored source slots -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch.Recovery

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (input : Input N)

lemma packed_read (store : Store (Batch.context base noQuantum N)) :
    SourceRecovery.packedValue (store.read (Batch.sourceRead base noQuantum N)) =
      LatticeFixedBatchRecoveryMachine.batchValue
        (SourceRecovery.decodeSource (store.read (Batch.sourceRead base noQuantum N)))
        (terminals base noQuantum N) store := by
  unfold SourceRecovery.packedValue SourceRecovery.recoverValue
    LatticeFixedBatchRecoveryMachine.batchValue
  apply congrArg (LatticeBatchRecoveryOutput.outputValue (N := N))
  apply congrArg (BatchRecovery.batchValue N (shortLogBits N) (tradeoffBits N))
  apply List.Vector.ext
  intro index
  simp only [SourceRecovery.decodeSamples, SourceRecovery.decodeOutcomes,
    LatticePairRecoveryBatch.preparedSamples, List.Vector.get_map, List.Vector.get_ofFn]
  congr 1

lemma sampled_parameter
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Batch.context base noQuantum N) Reference History)
    (normalized : state.IsNormalized)
    (sourceLaw : (state.toPMF normalized).map
      (fun entry => entry.1.read (Batch.sourceRead base noQuantum N)) =
        Batch.sourceDistribution input)
    (entry : Store (Batch.context base noQuantum N) × History)
    (positive : 0 < (state.block entry).mass) :
    entry.1.read (parameter base noQuantum N) =
      parameterValue input
        (SourceRecovery.decodeSource (entry.1.read (Batch.sourceRead base noQuantum N))) := by
  have supported := (ExecutionState.mem_support_toPMF_iff state normalized entry).mpr positive
  have observed : entry.1.read (Batch.sourceRead base noQuantum N) ∈
      (Batch.sourceDistribution input).support := by
    rw [← sourceLaw, PMF.mem_support_map_iff]
    exact ⟨entry, supported, rfl⟩
  exact SourceRecovery.sourceDistribution_parameter input _ observed

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch.Recovery
