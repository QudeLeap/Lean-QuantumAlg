/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Circuit
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Initialization
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Sampling.Reuse
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Size
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Scalar
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Parallel
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Primitives.QFT.Native.Size
import all QuantumAlg.Primitives.QFT.Source.Size
import all QuantumAlg.Primitives.ZReset.Bank
import all QuantumAlg.Primitives.ZReset.Size

/-! # Static limits of both physical resets and the unchanged oracle word -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.QueryModel
namespace Sampling.Reuse

open Execution
open scoped BigOperators

noncomputable section

variable {p : Nat} {E : PrimeFieldShortWeierstrass p}

private lemma reset_sequence_size {oracles : OracleModel} {ctx : RuntimeCtx .quantum}
    {allowAllocation : Bool}
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (readouts : List (ZReadout ctx)) :
    (ZReset.sequence (allowAllocation := allowAllocation)
      (ZReset.Bank.implementations (oracles := oracles) qubits) readouts BitWord.model).size ≤
      8 * readouts.length + 1 := by
  induction readouts with
  | nil => exact le_rfl
  | cons readout tail ih =>
    have head : (ZReset.circuit readout.wire readout.output
        (ZReset.Bank.implementations (oracles := oracles) qubits readout.wire)
        BitWord.model .empty allowAllocation).size = 7 :=
      ZReset.qubit_circuit_size (oracles := oracles) (allowAllocation := allowAllocation)
        (operations := BitWord.model) (services := .empty)
        readout.wire readout.output (qubits readout.wire)
    change 1 + (ZReset.circuit readout.wire readout.output
      (ZReset.Bank.implementations (oracles := oracles) qubits readout.wire)
      BitWord.model .empty allowAllocation).size + _ ≤ 8 * (tail.length + 1) + 1
    rw [head]
    omega

/-- Each reset stores the complete branch of both possible outcomes for all actual qubits. -/
lemma reset_size_le (I : ECDLPInstance E) {allowAllocation : Bool} :
    (reset (allowAllocation := allowAllocation) I).size ≤ 8 * Layout.totalQubits I + 1 := by
  have width : (context I).systemCount = Layout.totalQubits I := by
    have same := congrArg List.length (ecdlpReuse_sourceWires I)
    simpa only [QuantumLayout.wires_length] using same.symm
  have size := reset_sequence_size (oracles := model I) (allowAllocation := allowAllocation)
    (ecdlpReuse_qubits I) (ZReset.Bank.readouts (ecdlpReuse_qubits I) (scratch I))
  rw [ZReset.Bank.zResetBank_readouts_length, width] at size
  exact size

private lemma preparation_width_size (I : ECDLPInstance E)
    (expansion : FiniteCyclicDLP.OrderExpansion (problem I).order) :
    (FiniteCyclicDLP.OrderPreparation.Native.circuit (model I) (problem I) expansion).size ≤
      8 + 41 * FiniteCyclicDLP.orderWidth (problem I) := by
  have estimate := FiniteCyclicDLP.OrderPreparation.Native.source_preparation_size_le
    (model I) (problem I) expansion
  have width := FiniteCyclicDLP.OrderPreparation.Native.intrinsicWidth_le (problem I) expansion
  have gaps := FiniteCyclicDLP.OrderPreparation.orderPreparation_gaps_le_span expansion
  have order := FiniteCyclicDLP.OrderPreparation.first_le_last expansion
  have weightedGaps :
      (∑ gap : Fin expansion.gaps, 20 * FiniteCyclicDLP.OrderPreparation.gapWidth expansion gap) =
        20 * (expansion.last - expansion.first) := by
    rw [← Finset.mul_sum, FiniteCyclicDLP.OrderPreparation.orderPreparation_gapWidths_sum]
  change expansion.last + 1 ≤ FiniteCyclicDLP.orderWidth (problem I) at width
  unfold FiniteCyclicDLP.OrderPreparation.Native.intrinsicCodeAllowance at estimate
  rw [Finset.sum_add_distrib, weightedGaps] at estimate
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at estimate
  omega

private lemma paired_prefix_size {oracles : OracleModel} {width : Nat} (padding : Nat)
    (word : UnitaryCircuit AlgorithmGate.model oracles
      (QuantumSignature.qubits width).canonicalPlacement.layout) :
    (UnitaryCircuit.onBinaryPrefix padding (UnitaryCircuit.parallelBinary word word)).size =
      2 + 2 * word.size := by
  rw [UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size, UnitaryCircuit.parallelBinary,
    UnitaryCircuit.unitaryCircuit_parallel_size, UnitaryCircuit.unitaryCircuit_relabel_size]
  omega

/-- Charge the actual initialized preparation, group oracle, and both native inverse QFTs. -/
lemma nativeProgram_size_le (I : ECDLPInstance E)
    (expansion : FiniteCyclicDLP.OrderExpansion I.subgroupOrder) :
    let width := FiniteCyclicDLP.orderWidth (problem I)
    (nativeProgram I expansion).size ≤
      27 + 82 * width + 44 * (width * width + 4 * width + 2 * (width / 2) + 4) := by
  dsimp only
  have prepared := preparation_width_size I expansion
  have fourier := QuantumFourierTransform.Native.inverseCircuit_size_le (model I)
    (FiniteCyclicDLP.orderWidth (problem I))
  rw [QuantumFourierTransform.Native.inverseCodeSize, QuantumFourierTransform.Source.codeSize]
    at fourier
  have initial : (initializer I).size = 2 := by
    rw [initializer, UnitaryCircuit.unitaryCircuit_onBinarySuffix_size]
    rfl
  have oracle : (oracleLayer I).size = 1 := rfl
  simp only [nativeProgram, unitaryOfEqualWires_size,
    UnitaryCircuit.unitaryCircuit_seq_size, QueryModel.circuit, preparations, inverseQFTs,
    paired_prefix_size, initial, oracle]
  omega

end

end Sampling.Reuse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.QueryModel
