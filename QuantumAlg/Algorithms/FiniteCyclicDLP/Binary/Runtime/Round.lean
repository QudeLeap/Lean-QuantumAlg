/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Preparation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Concrete.Circuit.Exponents
import all QuantumAlg.Primitives.QFT.Native.Inverse
import all QuantumAlg.Primitives.ZReset.Bank
import all QuantumAlg.Primitives.ZReset.Sequence
import all QuantumAlg.Components.QuditShift.Qubit
import all QuantumAlg.Core.Execution.Measurement.Sequence
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.NativeModel

/-! # Actual binary sampling on one shared quantum bank -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution OrderPreparation.Runtime

noncomputable section

private def inverseFourierOriginal (geometry : Geometry) :
    UnitaryCircuit AlgorithmGate.model geometry.oracleModel geometry.layout :=
  UnitaryCircuit.tensor
    (ConcreteCircuitAccess.pairConsecutiveCircuit
      (QuantumFourierTransform.Native.inverseCircuit geometry.oracleModel geometry.phaseWidth))
    (UnitaryCircuit.identity AlgorithmGate.model geometry.oracleModel geometry.workspaceLayout)
    geometry.layout_disjoint

/-- The original parallel inverse Fourier words share the same original group spectator. -/
def inverseFourierWord (geometry : Geometry) :
    UnitaryCircuit (AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1)) geometry.oracleModel
      geometry.layout :=
  AlgorithmGate.Ratio.includeWord (inverseFourierOriginal geometry)

private def resetRealizations {ctx : RuntimeCtx .quantum} (geometry : Geometry)
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (wire : Fin ctx.systemCount) :
    QuditShift.Realizations (AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1))
      geometry.oracleModel ctx.quantumLayout wire :=
  fun amount =>
    let original := QuditShift.qubitRealizations ctx.quantumLayout wire (qubits wire)
      geometry.oracleModel amount
    ⟨AlgorithmGate.Ratio.includeWord original.circuit, fun environment =>
      (AlgorithmGate.Ratio.includeWord_matrix original.circuit environment).trans
        (original.matrix_eq environment)⟩

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry}
    {left right caller : RuntimeCtx .quantum}
    {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left geometry.orderWidth} {second : Bank right geometry.orderWidth}

/-- The physical round consumes the exact preparation supplied by the owned caller scope. -/
def roundWithPreparation (preparation : Circuit (geometry.model G) caller caller)
    (sameWires : geometry.layout.wires = caller.quantumLayout.wires)
    (qubits : ∀ wire : Fin caller.systemCount, (caller.quantumLayout.wire wire).dimension = 2)
    (readouts : List (ZReadout caller)) (resetScratch : CWriteRef caller (.finite 2)) :
    Circuit (geometry.model G) caller caller :=
  let beforeFourier := preparation.seq
    (.unitary (Execution.unitaryOfEqualWires geometry.layout caller.quantumLayout
      sameWires (oracleWord geometry)))
  beforeFourier.seq
    ((Circuit.unitary (Execution.unitaryOfEqualWires geometry.layout caller.quantumLayout
      sameWires (inverseFourierWord geometry))).seq
      ((Circuit.measurementSequence readouts).seq
        (ZReset.sequence (resetRealizations geometry qubits)
          (ZReset.Bank.readouts qubits resetScratch) BitWord.model
          (ClassicalFiniteGroupOracle.model G))))

/-- The full physical bank has 2t+n resident qubits. Every measurement returns its actual
bit to an existing retained cell; the physical reset then restores the same live bank. -/
def sampleRound (placement : BankPlacement separate first second caller)
    (inputs : Inputs geometry G caller)
    (sameWires : geometry.layout.wires = caller.quantumLayout.wires)
    (qubits : ∀ wire : Fin caller.systemCount, (caller.quantumLayout.wire wire).dimension = 2)
    (readouts : List (ZReadout caller)) (resetScratch : CWriteRef caller (.finite 2)) :
    Circuit (geometry.model G) caller caller :=
  roundWithPreparation (prepare placement inputs) sameWires qubits readouts resetScratch

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
