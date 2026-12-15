/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Batch
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Circuit
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import QuantumAlg.Core.Execution.Measurement.Size
import QuantumAlg.Primitives.QFT.Native.Size

/-! # Complete stored size of the original native-dimensional parallel sampler -/

namespace QuantumAlg.FiniteCyclicDLP.OrderBatch

open Execution

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]

private lemma paired_size (P : KnownOrderProblem G)
    (left : UnitaryCircuit AlgorithmGate.model (OrderOracle.model P) (OrderPreparation.layout P))
    (right : UnitaryCircuit AlgorithmGate.model (OrderOracle.model P)
      (OrderCircuit.secondLayout P)) :
    (OrderCircuit.withWorkspace P (OrderCircuit.pairCircuit P left right)).size =
      3 + left.size + right.size := by
  simp only [OrderCircuit.withWorkspace, OrderCircuit.pairCircuit,
    OrderPreparation.Native.castLayout_size, OrderPreparation.Native.tensor_size,
    UnitaryCircuit.unitaryCircuit_identity_size]
  omega

private def wordCodeSize (P : KnownOrderProblem G) (expansion : OrderExpansion P.order) : Nat :=
  9 + 2 * OrderPreparation.Native.intrinsicCodeAllowance expansion +
    2 * QuantumFourierTransform.Native.inverseCodeSize (OrderPreparation.width P)

private lemma word_size_le (P : KnownOrderProblem G) (expansion : OrderExpansion P.order) :
    (OrderCircuit.circuit P expansion).size ≤ wordCodeSize P expansion := by
  have prep := OrderPreparation.Native.source_preparation_size_le (OrderOracle.model P) P expansion
  have inverse := QuantumFourierTransform.Native.inverseCircuit_size_le
    (OrderOracle.model P) (OrderPreparation.width P)
  have query : (OrderOracle.circuit AlgorithmGate.model P).size = 1 := rfl
  rw [OrderCircuit.circuit, UnitaryCircuit.unitaryCircuit_seq_size,
    UnitaryCircuit.unitaryCircuit_seq_size, query,
    OrderCircuit.preparations, OrderCircuit.inverseQFTs, paired_size, paired_size,
    UnitaryCircuit.unitaryCircuit_relabel_size, UnitaryCircuit.unitaryCircuit_relabel_size,
    wordCodeSize]
  omega

private lemma family_size_le (P : KnownOrderProblem G) (expansion : OrderExpansion P.order)
    (count : Nat) :
    (familyProgram P expansion count).size ≤ 1 + count * (wordCodeSize P expansion + 1) := by
  induction count with
  | zero => simp only [familyProgram, UnitaryCircuit.unitaryCircuit_identity_size, Nat.zero_mul,
      Nat.add_zero, le_refl]
  | succ count previous =>
    rw [familyProgram, UnitaryCircuit.unitaryCircuit_parallel_size, lastProgram,
      UnitaryCircuit.unitaryCircuit_relabel_size, Nat.succ_mul]
    have word := word_size_le P expansion
    omega

/-- Charges the retained cells, every stored bank word and the terminal measurement pass. -/
def samplingCodeSize (P : KnownOrderProblem G) (count : Nat)
    (expansion : OrderExpansion P.order) : Nat :=
  9 + 4 * (count * OrderExecution.sampleWidth P) + count * (wordCodeSize P expansion + 1)

lemma sampling_code_size_le (P : KnownOrderProblem G) (count : Nat)
    (expansion : OrderExpansion P.order) :
    (code P count expansion).size ≤ samplingCodeSize P count expansion := by
  have prepared : (preparationCode P count).size = 1 := rfl
  have readoutsCount : (allReadouts P count).length = count * OrderExecution.sampleWidth P := by
    rw [allReadouts, List.length_flatten, List.map_ofFn]
    have same : (fun slot : Fin count => (readouts P slot).length) =
        fun _ => OrderExecution.sampleWidth P := by
      funext slot
      simp only [readouts, List.length_ofFn]
    change (List.ofFn fun slot : Fin count => (readouts P slot).length).sum = _
    rw [same, List.ofFn_const, List.sum_replicate_nat]
  have allocated : (allocationCode P count).size =
      2 * (count * OrderExecution.sampleWidth P) + 1 :=
    MeasurementCells.allocate_size (model := OrderExecution.model P) (bankContext P count)
      2 (count * OrderExecution.sampleWidth P)
  rw [code, beforeMeasurement, Circuit.circuit_seq_size, Circuit.circuit_seq_size,
    Circuit.circuit_seq_size, prepared, allocated,
    programs, Circuit.circuit_unitary_size, nativeFamilyProgram, Execution.unitaryOfEqualWires_size,
    readoutCode, Circuit.measurementSequence_size, readoutsCount, samplingCodeSize]
  have family := family_size_le P expansion count
  omega

end

end QuantumAlg.FiniteCyclicDLP.OrderBatch
