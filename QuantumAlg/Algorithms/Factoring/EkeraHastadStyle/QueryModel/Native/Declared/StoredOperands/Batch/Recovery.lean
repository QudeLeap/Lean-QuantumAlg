/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Recovery.Input
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime

/-!
# Recovery consumes the same actual stored observations

The first and later batches recover the factor from their original physical
sample slots and the caller's actual borrowed modulus.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

/-- Recovery reads the same retained row sequence, parameter, and actual borrowed modulus. -/
def batchRecover : Circuit (model N) (Batch.context base noQuantum N)
    (Batch.context base noQuantum N) :=
  LatticeBatchRecoveryWorkspace.withWorkspaces (model := model N)
    (Batch.context base noQuantum N) N fun
    top _topDistinct topTransport _topSeparated cells pairTransport _certificates =>
      LatticeBatchRecoveryWorkspaceBody.runtimeInto (bankModulus base noQuantum N modulus)
        (LatticeFixedBatchRecoveryMachine.bodyRefs (Batch.Recovery.parameter base noQuantum N)
          (Batch.Recovery.terminals base noQuantum N) (Batch.factorRef base noQuantum N)
          top topTransport cells pairTransport)

/-- The existing native recovery correctness API applies to this same witness-free syntax. -/
lemma batchRecover_eq_runtimeInto (input : Input N) :
    batchRecover base noQuantum N modulus =
      LatticeFixedBatchRecoveryMachine.runtimeInto (model := model N)
        (Batch.context base noQuantum N) input (bankModulus base noQuantum N modulus)
        (Batch.Recovery.parameter base noQuantum N) (Batch.Recovery.terminals base noQuantum N)
        (Batch.factorRef base noQuantum N) := rfl

/-- The original first-batch setup, observations and real factor recovery. -/
def initialBatch : Circuit (model N) base (Batch.context base noQuantum N) :=
  .seq (initialSampleBatch base noQuantum N modulus) (batchRecover base noQuantum N modulus)

/-- A later batch draws once, resets sixteen times, and recovers its actual factor. -/
def reusedBatch : Circuit (model N) (Batch.context base noQuantum N)
    (Batch.context base noQuantum N) :=
  .seq (laterSampleBatch base noQuantum N modulus) (batchRecover base noQuantum N modulus)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
