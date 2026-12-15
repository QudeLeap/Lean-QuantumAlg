/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.NativeAccounting
import all QuantumAlg.Primitives.QFT.Native.Size
import all QuantumAlg.Primitives.ZReset.Size
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # Static syntax of the actual Fourier, measurement and reset stages -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

private lemma inverseFourierWord_size (geometry : Geometry) :
    (inverseFourierWord geometry).size ≤
      3 + 2 * QuantumFourierTransform.Native.inverseCodeSize geometry.phaseWidth := by
  have original := AlgorithmGate.Ratio.includeWord_size (numeratorWidth := 1)
    (denominatorWidth := geometry.orderWidth + 1) (inverseFourierOriginal geometry)
  change (inverseFourierWord geometry).size = _ at original
  rw [original]
  let word := QuantumFourierTransform.Native.inverseCircuit geometry.oracleModel
    geometry.phaseWidth
  change 1 + (1 + word.size +
    (word.relabel (UnitaryCircuit.binarySuffixShift geometry.phaseWidth)).size) + 1 ≤ _
  have bound := QuantumFourierTransform.Native.inverseCircuit_size_le geometry.oracleModel
    geometry.phaseWidth
  have same := UnitaryCircuit.unitaryCircuit_relabel_size word
    (UnitaryCircuit.binarySuffixShift geometry.phaseWidth)
  rw [same]
  change word.size ≤ _ at bound
  omega

private lemma resetRealizations_size {ctx : RuntimeCtx .quantum} (geometry : Geometry)
    (qubits : ∀ position : Fin ctx.systemCount, (ctx.quantumLayout.wire position).dimension = 2)
    (wire : Fin ctx.systemCount) (amount : Fin (ctx.quantumLayout.wire wire).dimension) :
    (resetRealizations geometry qubits wire amount).circuit.size ≤ 1 := by
  change (AlgorithmGate.Ratio.includeWord (numeratorWidth := 1)
    (denominatorWidth := geometry.orderWidth + 1)
    (QuditShift.qubitShiftCircuit ctx.quantumLayout wire (qubits wire)
      geometry.oracleModel amount)).size ≤ 1
  rw [AlgorithmGate.Ratio.includeWord_size]
  unfold QuditShift.qubitShiftCircuit
  split <;> exact le_rfl

private lemma measurementSequence_size {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (readouts : List (ZReadout ctx)) :
    (Circuit.measurementSequence (gates := gates) (oracles := oracles) (operations := operations)
      (classicalOracles := services) (allowAllocation := true) readouts).size =
      2 * readouts.length + 1 := by
  induction readouts with
  | nil => rfl
  | cons head rest ih =>
    change 1 + 1 + _ = 2 * (rest.length + 1) + 1
    rw [ih]
    omega

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}

private lemma resetSequence_size
    (qubits : ∀ position : Fin ctx.systemCount, (ctx.quantumLayout.wire position).dimension = 2)
    (readouts : List (ZReadout ctx)) :
    (ZReset.sequence (resetRealizations geometry qubits) readouts BitWord.model
      (ClassicalFiniteGroupOracle.model G)).size ≤ 8 * readouts.length + 1 := by
  induction readouts with
  | nil => exact le_rfl
  | cons head tail ih =>
    have headBound := ZReset.circuit_size_le (services := ClassicalFiniteGroupOracle.model G)
      (operations := BitWord.model) (allowAllocation := true) head.wire head.output
      (resetRealizations geometry qubits head.wire) 1 (resetRealizations_size geometry qubits
        head.wire)
    have dimension : (ctx.quantumLayout.wire head.wire).dimension.val = 2 :=
      congrArg PNat.val (qubits head.wire)
    rw [dimension] at headBound
    change 1 + _ + _ ≤ 8 * (tail.length + 1) + 1
    omega

/-- Physical sampling stores both inverse Fourier words and every reset correction arm. -/
lemma roundWithPreparation_size_le (preparation : Circuit (geometry.model G) ctx ctx)
    (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (qubits : ∀ position : Fin ctx.systemCount, (ctx.quantumLayout.wire position).dimension = 2)
    (readouts : List (ZReadout ctx)) (scratch : CWriteRef ctx (.finite 2))
    (prepareLimit : Nat) (prep : preparation.size ≤ prepareLimit) :
    (roundWithPreparation preparation same qubits readouts scratch).size ≤
      prepareLimit + 14 + 2 * QuantumFourierTransform.Native.inverseCodeSize geometry.phaseWidth +
      2 * readouts.length + 8 * ctx.systemCount := by
  unfold roundWithPreparation
  simp only [Circuit.circuit_seq_size, Circuit.circuit_unitary_size, unitaryOfEqualWires_size]
  have query : (oracleWord geometry).size = 1 := rfl
  have fourier := inverseFourierWord_size geometry
  have measured := measurementSequence_size
    (gates := AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1))
    (oracles := geometry.oracleModel) (operations := BitWord.model)
    (services := ClassicalFiniteGroupOracle.model G) readouts
  have reset := resetSequence_size (geometry := geometry) (G := G) qubits
    (ZReset.Bank.readouts qubits scratch)
  rw [ZReset.Bank.zResetBank_readouts_length] at reset
  omega

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
