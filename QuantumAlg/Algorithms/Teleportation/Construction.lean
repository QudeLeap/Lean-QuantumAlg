/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Teleportation.Native.Words
import all QuantumAlg.Algorithms.Teleportation.Native.Words
import all QuantumAlg.Algorithms.Teleportation.Geometry
import all QuantumAlg.Components.Gates.Construction
import all QuantumAlg.Components.Gates.Operator
import all QuantumAlg.Core.Execution.Output

/-!
# Native measurement and feedback for one teleportation block

The code executes Alice's CNOT and Hadamard, writes both measured outcomes to
their actual cells, and uses those cells to choose Bob's X then Z correction
[dW19, qcnotes.tex:790,802,804]. No classical message is invented by a proof.
The current language does not model communication events or Alice/Bob locality;
the separately retained communication profile is not a transmission trace.
-/

namespace QuantumAlg.QuantumTeleportation.Block

noncomputable section

open Execution Gate

def correctionGate (operator : UnitaryOperator (Qubits 1)) :
    UnitaryCircuit AlgorithmGate.model .empty context.quantumLayout :=
  onContext (Gate.singleQubitAt layout .empty operator 2 rfl)

def correctionIdle : UnitaryCircuit AlgorithmGate.model .empty context.quantumLayout :=
  onContext (.identity AlgorithmGate.model .empty layout)

/-- Read one actual finite observation and execute its fixed correction arm. -/
def feedbackArm (index : Fin 2) (operator : UnitaryOperator (Qubits 1)) :
    Circuit model context context false :=
  .ifOutcome (.vectorGet resultInput index) 1
    (.unitary (correctionGate operator)) (.unitary correctionIdle)

/-- Bob executes the measured X arm before the measured Z arm on the same physical wire. -/
def feedbackCode : Circuit model context context false :=
  (feedbackArm 1 XOp).seq (feedbackArm 0 ZOp)

/-- One actual fixed-context program with native gates, Z writes and fixed feedback. -/
public def code : Circuit model context context false :=
  .seq (.unitary (onContext aliceWord))
    (.seq (Circuit.measurementSequence readouts) feedbackCode)

/-- Every system and stored result is retained; the classical output reads the measured cells. -/
public def algorithm : Algorithm model context context (.fixedVector 2 (.finite 2)) false where
  run := { code := code, output := Output.all context (.read resultInput) }

end

end QuantumAlg.QuantumTeleportation.Block
