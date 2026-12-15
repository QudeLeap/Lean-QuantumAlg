/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Hadamard
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Parity.Semantics
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.Measurement.Sequence.Matrix

/-! # Readouts, paid packing and observed correction on an existing result word -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {width : Nat}

/-- The corresponding actual result-wire position in the full live runtime context. -/
def resultWire (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : EncodedBit encoding) : Fin ctx.systemCount :=
  positionsOfEqualWires physical.toQuantum ctx.quantumLayout sameWires target.wire

/-- The same ordered physical wire record retains its original qubit dimension. -/
lemma resultWire_qubit (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : EncodedBit encoding) :
    (ctx.quantumLayout.wire (resultWire physical sameWires target)).dimension = 2 :=
  congrArg QuantumWire.dimension
    (wireAtCorrespondingPosition physical.toQuantum ctx.quantumLayout sameWires target.wire)

/-- Cast only the certified finite shape of one existing classical measurement cell. -/
def finiteOutput {dimension : ℕ+} (qubit : dimension = 2)
    (output : CWriteRef ctx (.finite 2)) : CWriteRef ctx (.finite dimension) :=
  Eq.mpr (congrArg (fun size : ℕ+ => CWriteRef ctx (.finite size)) qubit) output

/-- The original finite outcome cells, in the original physical result-word order. -/
def resultInput (output : Fin width → CWriteRef ctx (.finite 2)) :
    CInputRef ctx (.fixedVector width (.finite 2)) :=
  .fixedVector fun index => .storage (output index).toCStorageRef

/-- One actual result wire writes its measured finite value into its supplied existing cell. -/
def resultReadout (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : EncodedBit encoding) (output : CWriteRef ctx (.finite 2)) : ZReadout ctx where
  wire := resultWire physical sameWires target
  output := finiteOutput (resultWire_qubit physical sameWires target) output

/-- The actual sequence names every original result wire and its real writable outcome cell. -/
def resultReadouts (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2)) :
    List (ZReadout ctx) :=
  List.ofFn fun index => resultReadout physical sameWires (target.bit index) (output index)

/-- The actual nominal instruction materializes the measured finite readings as mask bits. -/
def resultPackOp (output : Fin width → CWriteRef ctx (.finite 2))
    (mask : CWriteRef ctx (.bits width)) :
    ClassicalOp (.fixedVector width (.finite 2)) (.bits width) ctx ctx :=
  .packFiniteBits width ctx (resultInput output) mask

/-- Interpret only the actual stored mask bits, in result-word least-significant-first order. -/
def resultConstant : CShape.Value (.bits width) → Fin (2 ^ width)
  | .bits bits => ⟨Nat.ofBits bits, Nat.ofBits_lt_two_pow _⟩

/-- Each selected reset X is controlled by exactly its corresponding actual stored mask bit. -/
lemma resultConstant_testBit (value : CShape.Value (.bits width)) (index : Fin width) :
    (resultConstant value).val.testBit index.val = (value.bitGet index).toBool := by
  cases value with
  | bits bits => exact Nat.testBit_ofBits_lt _ index.val index.isLt

local instance {A : Type} : DecidableEq A := Classical.decEq A

/-- The real final Store after the named outcome writes and paid packing instruction. -/
def measuredWordFinalStore (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
    (mask : CWriteRef ctx (.bits width)) (store : Store ctx)
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires target output)).Path) : Store ctx :=
  (Circuit.writeMeasurementPath (gates := AlgorithmGate.model) (oracles := oracles)
    (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
    (resultReadouts physical sameWires target output) store path).applyOp (resultPackOp output mask)

/-- The actual stored-mask selected physical X correction for this real original Store and path. -/
def measuredWordCorrection (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding width)
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (output : Fin width → CWriteRef ctx (.finite 2)) (mask : CWriteRef ctx (.bits width))
    (store : Store ctx)
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires target output)).Path) :
    UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout :=
  unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    (wordXProgram physical oracles target distinct
      (resultConstant ((measuredWordFinalStore (oracles := oracles) (services := services)
        physical sameWires target output mask store path).read (.storage mask.toCStorageRef))))

private lemma resultPack_execute (output : Fin width → CWriteRef ctx (.finite 2))
    (mask : CWriteRef ctx (.bits width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (MaskParity.instruction (resultPackOp output mask)).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := MaskParity.instructionStep (oracles := oracles) (services := services)
          (resultPackOp output mask) entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) :=
  Circuit.execute_classical_mapClassical environment
    (BitWord.application (resultPackOp output mask))
    (resultPackOp output mask).eval (BitWord.bitWord_application_evaluate _) Reference state

/-- One actual outcome branch of the same original physical parallel H/MZ/reset program. -/
def measuredWordKraus (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding width)
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (output : Fin width → CWriteRef ctx (.finite 2)) (mask : CWriteRef ctx (.bits width))
    (store : Store ctx)
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires target output)).Path)
    (environment : oracles.Interpretation) (Reference : Register) :
    HilbertOperator (Register.prod ctx.register Reference) :=
  (UnitaryOperator.prodTensor
    ((measuredWordCorrection (services := services) physical sameWires target distinct
      output mask store path).matrix environment)
    (1 : UnitaryOperator Reference) : HilbertOperator (Register.prod ctx.register Reference)) *
    Circuit.measurementPathProjector (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (services := services) (allowAllocation := false)
      (resultReadouts physical sameWires target output) Reference path *
    (UnitaryOperator.prodTensor
      ((unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (wordHadamardProgram physical oracles target distinct)).matrix environment)
      (1 : UnitaryOperator Reference) : HilbertOperator (Register.prod ctx.register Reference))

end

end QuantumAlg.EncodedBit.WindowLookup
