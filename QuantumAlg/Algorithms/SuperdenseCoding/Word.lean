/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.SuperdenseCoding.Geometry
public import QuantumAlg.Components.Gates.Construction
public import QuantumAlg.Core.Base.UnitaryCircuit.Binary.Parallel.Matrix
import all QuantumAlg.Algorithms.SuperdenseCoding.Geometry
import all QuantumAlg.Core.Base.UnitaryCircuit.Physical
import all QuantumAlg.Core.Base.Gate.Placement.Canonical
import all QuantumAlg.Core.Base.Layout.Signature
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Components.Gates.Construction
import all QuantumAlg.Components.Gates.Operator

/-! # The mathematical source word on the original ordered Bell systems -/

namespace QuantumAlg.SuperdenseCoding.Execution
noncomputable section

open QuantumAlg.Execution Gate

/-- One real CNOT uses the declaration's canonical two-wire placement. -/
def cnot : UnitaryCircuit AlgorithmGate.model .empty blockLayout :=
  .native (GateModel.Application.canonical AlgorithmGate.model .cnot)

def selectedGate (selected : Bool) (operator : UnitaryOperator (Qubits 1)) :
    UnitaryCircuit AlgorithmGate.model .empty blockLayout :=
  if selected then Gate.singleQubitAt blockLayout .empty operator (0 : Fin 2) rfl
  else .identity AlgorithmGate.model .empty blockLayout

/-- Alice's actual native X-then-Z encoding on her half of the supplied Bell pair. -/
def encodingWord (first second : Bool) : UnitaryCircuit AlgorithmGate.model .empty blockLayout :=
  (selectedGate first XOp).seq (selectedGate second ZOp)

/-- Bob's actual CNOT-then-H decoder, retaining both original physical systems. -/
def decodingWord : UnitaryCircuit AlgorithmGate.model .empty blockLayout :=
  cnot.seq (Gate.singleQubitAt blockLayout .empty HOp (0 : Fin 2) rfl)

/-- A selected block contains exactly the source's encoding and decoding instructions. -/
def blockWord (first second : Bool) : UnitaryCircuit AlgorithmGate.model .empty blockLayout :=
  (encodingWord first second).seq decodingWord

/-- Parallel words retain the actual disjoint consecutive Bell pairs. -/
public def word : (count : Nat) → SuperdenseMessage count →
    UnitaryCircuit AlgorithmGate.model .empty (layout count)
  | 0, _ => .identity AlgorithmGate.model .empty (layout 0)
  | count + 1, bits =>
      (word count (fun index => bits index.castSucc)).parallelBinary
        (blockWord (bits (Fin.last count)).1 (bits (Fin.last count)).2)

/-- The finite stored message, read without arithmetic or an invented decoded value. -/
def storedBits {count : Nat} (value : CShape.Value (messageShape count)) :
    SuperdenseMessage count := fun index =>
  (decide ((value.get index).first.toFin.val = 1),
    decide ((value.get index).second.toFin.val = 1))

/-- Place the same actual parallel word onto all original live context wires. -/
public def placedWord (count : Nat) (bits : SuperdenseMessage count) :
    UnitaryCircuit AlgorithmGate.model .empty (context count).quantumLayout :=
  unitaryOfEqualWires _ _ (context_wires count) (word count bits)

/-- Every selected operation comes from the actual classical input cell. -/
public def selectedWord (count : Nat) (value : CShape.Value (messageShape count)) :
    UnitaryCircuit AlgorithmGate.model .empty (context count).quantumLayout :=
  placedWord count (storedBits value)


end
end QuantumAlg.SuperdenseCoding.Execution
