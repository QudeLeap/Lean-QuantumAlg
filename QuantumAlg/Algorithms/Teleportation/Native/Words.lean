/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Teleportation.Geometry
public import QuantumAlg.Core.Algorithm.Problem
public import QuantumAlg.Core.Execution.Measurement.Sequence
public import QuantumAlg.Components.Gates.Construction
public import QuantumAlg.Core.Base.UnitaryCircuit.Binary.Prefix
import all QuantumAlg.Algorithms.Teleportation.Geometry
import all QuantumAlg.Components.Gates.Construction
import all QuantumAlg.Components.Gates.Operator
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.QubitReadouts
import all QuantumAlg.Core.Execution.Output

/-!
# Original native words on one supplied teleportation block

The actual CNOT/H word, the two retained X/Z choices and equal-wire placement
keep their original definitions. These primitives contain no measured
feedback circuit, classical branch constructor or algorithm wrapper.
-/

namespace QuantumAlg.QuantumTeleportation.Block

noncomputable section

open Execution Gate

/-- Standard native one-qubit and CNOT grants, without an oracle or classical service. -/
public abbrev model : ExecutionModel := .quantum AlgorithmGate.model .empty

/-- One canonical native CNOT on Alice's ordered two physical systems. -/
def aliceCnot : UnitaryCircuit AlgorithmGate.model .empty
    (QuantumSignature.qubits 2).canonicalPlacement.layout :=
  .native (GateModel.Application.canonical AlgorithmGate.model .cnot)

/-- Alice's native Bell measurement word before the actual Z readouts. -/
public def aliceWord : UnitaryCircuit AlgorithmGate.model .empty layout :=
  (UnitaryCircuit.onBinaryPrefix 1 aliceCnot).seq
    (Gate.singleQubitAt layout .empty HOp 0 rfl)

/-- The two selected corrections are emitted in the source's X-then-Z order. -/
public def correctionWord (first second : Bool) :
    UnitaryCircuit AlgorithmGate.model .empty layout :=
  (if second then Gate.singleQubitAt layout .empty XOp 2 rfl
    else .identity AlgorithmGate.model .empty layout).seq
    (if first then Gate.singleQubitAt layout .empty ZOp 2 rfl
      else .identity AlgorithmGate.model .empty layout)

/-- Place a native word using equality of the complete physical wire list. -/
def onContext (word : UnitaryCircuit AlgorithmGate.model .empty layout) :
    UnitaryCircuit AlgorithmGate.model .empty context.quantumLayout :=
  unitaryOfEqualWires layout context.quantumLayout layout_wires_eq_context word

/-- Bob's feedback reads each actual finite value just written by Alice's measurement. -/
public def selectedCorrection (value : CShape.Value (.fixedVector 2 (.finite 2))) :
    UnitaryCircuit AlgorithmGate.model .empty context.quantumLayout :=
  onContext (correctionWord (QubitReadouts.mask value 0) (QubitReadouts.mask value 1))

end

end QuantumAlg.QuantumTeleportation.Block
