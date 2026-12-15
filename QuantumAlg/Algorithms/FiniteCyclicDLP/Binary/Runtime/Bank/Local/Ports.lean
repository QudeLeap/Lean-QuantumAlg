/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Local
import all QuantumAlg.Core.Execution.Context.Layout

/-! # Actual paid bank wires retain their physical identities and little-endian addresses -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace Gate.ClassicalMask OrderPreparation.Runtime

noncomputable section

variable {caller : RuntimeCtx .quantum} {width : Nat} (bank : OwnedBank caller)
    (cells : Cells caller (bankWorkShapes width)) (distinct : cells.Distinct)

/-- The bank's classical scratch adds no wire to the original local physical slice. -/
lemma bankLocal_wires :
    bank.layout.wires = (bankLocalContext bank cells distinct).quantumLayout.wires := by
  rw [RuntimeCtx.quantumLayout_wires]
  change bank.layout.wires = (bankLocalEntries bank cells).flatMap RuntimeEntry.quantumWires
  rw [bankLocalEntries, List.flatMap_append, cellEntries_wires, List.nil_append]
  simp only [List.flatMap_cons, List.flatMap_nil, RuntimeEntry.quantumWires, List.append_nil]

/-- The original width indexes the actual physical systems of the placed child. -/
def bankLocalPorts : Fin bank.count ↪ Fin (bankLocalContext bank cells distinct).systemCount :=
  (positionsOfEqualWires bank.layout (bankLocalContext bank cells distinct).quantumLayout
    (bankLocal_wires bank cells distinct)).toEmbedding

lemma bankLocalPorts_wire (index : Fin bank.count) :
    ((bankLocalContext bank cells distinct).quantumLayout.wire
      (bankLocalPorts bank cells distinct index)) = bank.layout.wire index :=
  wireAtCorrespondingPosition bank.layout (bankLocalContext bank cells distinct).quantumLayout
    (bankLocal_wires bank cells distinct) index

/-- The executed word's actual logical ports match the old binary placement, including padding. -/
lemma bankInLocalContext_ports (fits : width + 1 ≤ bank.count)
    (qubits : ∀ wire : Fin bank.count, (bank.layout.wire wire).dimension = 2)
    (bit : Fin (width + 1)) :
    (bankInLocalContext bank cells distinct fits qubits).position bit =
      bankLocalPorts bank cells distinct (WireAddress.littleEndianWire (bit.castLE fits)) := by
  let localBank : OwnedBank (bankLocalContext bank cells distinct) :=
    ⟨cellEntries cells, [], bank.key, bank.count, bank.layout, rfl⟩
  let target := littleEndianOwnedTarget localBank fits qubits
  change target.contextPosition bit = _
  apply target.ownedTarget_contextPosition_unique bit
  exact congrArg QuantumWire.identity (bankLocalPorts_wire bank cells distinct _)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
