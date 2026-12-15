/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Util.FiniteCyclicDLP
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Endpoint.Run
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Reusable.Size
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Recovery.Native.Size

/-! # Independent sampling and recovery sizes for the original binary protocol -/

namespace QuantumAlg.FiniteCyclicDLP.BinaryEndpoint

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]

local notation "recoverySize" => OrderRecovery.Native.recoveryCodeSize

/-- A circuit-size bound for recovery from the retained samples. -/
public def retainedRecoveryCodeSize (P : KnownOrderProblem G) : Nat :=
  2 + recoverySize (OrderPreparation.width P) (sampleCount P)

lemma retainedRecovery_size_le (P : KnownOrderProblem G) :
    (retainedRecovery P).size ≤ retainedRecoveryCodeSize P := by
  rw [binaryEndpoint_retainedRecovery_sequence, Circuit.circuit_seq_size,
    retainedRecoveryCodeSize]
  have allocate : (outputAllocation P).size = 1 := rfl
  rw [allocate]
  apply Nat.add_le_add_left
  by_cases trivial : P.order = 1
  · rw [binaryEndpoint_recoveryCircuit_order_one P trivial, OrderRecovery.Native.zeroInto_size]
    unfold OrderRecovery.Native.recoveryCodeSize
    omega
  · rw [binaryEndpoint_recoveryCircuit_nontrivial P trivial]
    exact OrderRecovery.Native.recoveryInto_size_le P (recoverySpec P trivial)
      (sampleCount P) (retainedSample P) (outputRef P)

/-- A circuit-size bound for the full retained-sample binary endpoint. -/
public def binaryCodeSize (P : KnownOrderProblem G) : Nat :=
  2 + Reusable.initialCodeSize P (sampleCount P) +
    (1 + sampleCount P * (Reusable.roundCodeSize P (OrderExecution.canonicalExpansion P) + 1)) +
    retainedRecoveryCodeSize P

lemma binaryCode_size_le (P : KnownOrderProblem G) : (code P).size ≤ binaryCodeSize P := by
  rw [code, Circuit.circuit_seq_size, Reusable.code, Circuit.circuit_seq_size,
    Reusable.initialCode_size, binaryCodeSize]
  have sampled := Reusable.rounds_size_le P (sampleCount P) (OrderExecution.canonicalExpansion P)
  have recovered := retainedRecovery_size_le P
  omega

end

end QuantumAlg.FiniteCyclicDLP.BinaryEndpoint
