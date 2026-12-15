/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Util.FiniteCyclicDLP
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Run
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Batch.Size
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Recovery.Native.Size

/-! # Stored size of the original complete native-dimensional protocol -/

namespace QuantumAlg.FiniteCyclicDLP.OrderEndpoint

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]

local notation "recoverySizeAllowance" => OrderRecovery.Native.recoveryCodeSize
local notation "batchSizeAllowance" => OrderBatch.samplingCodeSize

/-- Stored size allowance for the original retained recovery. -/
public def retainedRecoveryCodeSize (P : KnownOrderProblem G) : Nat :=
  2 + recoverySizeAllowance (OrderPreparation.width P) (sampleCount P)

lemma retainedRecovery_size_le (P : KnownOrderProblem G) :
    (retainedRecovery P).size ≤ retainedRecoveryCodeSize P := by
  rw [retainedRecovery_sequence, Circuit.circuit_seq_size, retainedRecoveryCodeSize]
  have allocated : (outputAllocation P).size = 1 := rfl
  rw [allocated]
  apply Nat.add_le_add_left
  by_cases trivial : P.order = 1
  · rw [recoveryCircuit_order_one P trivial, OrderRecovery.Native.zeroInto_size]
    unfold OrderRecovery.Native.recoveryCodeSize
    omega
  · rw [recoveryCircuit_nontrivial P trivial]
    exact OrderRecovery.Native.recoveryInto_size_le P (recoverySpec P trivial)
      (sampleCount P) (retainedSample P) (outputRef P)

/-- Stored size allowance for the original fresh sampling banks. -/
public def orderedSamplingCodeSize (P : KnownOrderProblem G) : Nat :=
  batchSizeAllowance P (sampleCount P) (OrderExecution.canonicalExpansion P)

/-- Stored size allowance for the complete ordered sampler and recovery. -/
public def orderedCodeSize (P : KnownOrderProblem G) : Nat :=
  1 + orderedSamplingCodeSize P + retainedRecoveryCodeSize P

lemma ordered_code_size_le (P : KnownOrderProblem G) : (code P).size ≤ orderedCodeSize P := by
  rw [code, Circuit.circuit_seq_size, orderedCodeSize]
  exact Nat.add_le_add
    (Nat.add_le_add_left
      (OrderBatch.sampling_code_size_le P (sampleCount P) (OrderExecution.canonicalExpansion P)) 1)
    (retainedRecovery_size_le P)

end

end QuantumAlg.FiniteCyclicDLP.OrderEndpoint
