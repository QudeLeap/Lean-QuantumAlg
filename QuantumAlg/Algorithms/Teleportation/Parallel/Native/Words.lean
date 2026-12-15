/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Teleportation.Parallel.Geometry
public import QuantumAlg.Algorithms.Teleportation.Native.Words
public import QuantumAlg.Core.Base.UnitaryCircuit.Binary.Parallel
import all QuantumAlg.Algorithms.Teleportation.Parallel.Geometry
import all QuantumAlg.Algorithms.Teleportation.Native.Words
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.Output

/-!
# Original native words on the complete supplied teleportation bank

All original native model, word, finite readout and equal-wire placement
definitions are retained. The bank exposes the same concrete matrices without
constructing a measured-feedback branch or a second executable algorithm.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel

noncomputable section

open Execution

/-- The same native model as the one-block measured protocol. -/
public abbrev model : ExecutionModel := Block.model

/-- Alice's original native words placed on consecutive independent physical triples. -/
public def aliceWord : (count : Nat) →
    UnitaryCircuit AlgorithmGate.model .empty (layout count)
  | 0 => .identity AlgorithmGate.model .empty (layout 0)
  | count + 1 => UnitaryCircuit.parallelBinary Block.aliceWord (aliceWord count)

/-- Bob's selected native corrections on all original final positions of the triples. -/
public def correctionWord : (count : Nat) → (Fin count → Bool × Bool) →
    UnitaryCircuit AlgorithmGate.model .empty (layout count)
  | 0, _ => .identity AlgorithmGate.model .empty (layout 0)
  | count + 1, bits =>
      UnitaryCircuit.parallelBinary (Block.correctionWord (bits 0).1 (bits 0).2)
        (correctionWord count (fun index => bits index.succ))

/-- The branch derives each correction selector from its actual finite stored value. -/
def storedBits {count : Nat} (value : CShape.Value (resultShape count)) :
    Fin count → Bool × Bool := fun index =>
  (decide ((value.get index).first.toFin.val = 1),
    decide ((value.get index).second.toFin.val = 1))

/-- The full native word uses exactly the supplied live quantum layout. -/
def onContext (count : Nat)
    (word : UnitaryCircuit AlgorithmGate.model .empty (layout count)) :
    UnitaryCircuit AlgorithmGate.model .empty (context count).quantumLayout :=
  unitaryOfEqualWires _ _ (context_wires count) word

/-- The selected word reads all real measurement cells before applying Bob's gates. -/
public def selectedCorrection (count : Nat) (value : CShape.Value (resultShape count)) :
    UnitaryCircuit AlgorithmGate.model .empty (context count).quantumLayout :=
  onContext count (correctionWord count (storedBits value))

end

end QuantumAlg.QuantumTeleportation.Parallel
