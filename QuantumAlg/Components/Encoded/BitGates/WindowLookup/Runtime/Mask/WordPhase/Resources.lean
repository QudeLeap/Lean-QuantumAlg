/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Program
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.PhaseRow.Events
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Size

/-! # Native feedback on one physical word-parity row -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase

open Execution ClassicalWorkspace Gate.ClassicalMask RuntimeParity.Word

noncomputable section

variable {extra : Nat} {Data : Type} {encoding : BinaryLabelEncoding Data} {columns : Nat}
  {outer inner : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (regs : Registers extra inner) (lift : Transport outer inner)
  (physical : QubitLayout encoding.width)
  (wires : physical.toQuantum.wires = inner.quantumLayout.wires)
  (placement : OwnedTarget inner columns)
  (cells : Cells outer (copyShapes columns)) (distinct : cells.Distinct)
  (temporary : CWriteRef outer .bit)
  (table : Fin columns → CInputRef outer (.unsignedWord (extra + 3)))
  (selector : EncodedBit encoding) (target : EncodedBit.Word encoding columns)
  (outside : ∀ index, selector.wire ≠ (target.bit index).wire) (height : Nat)

def envelope (extra : Nat) (services : ClassicalOracleModel) (columns : Nat) :
    ResourcePool (Model .empty services) :=
  columns • ResourcePool.ofList (Registers.events extra) +
    AlgorithmGate.gateEnvelope BitWord.model services 2 (2 * columns - 1) 0

def storedSize (extra columns height : Nat) : Nat :=
  2 + columns * (10 + 4 * passes extra) + MaskControlled.controlledStoredSize columns height true

lemma code_size :
    (code (services := services) regs lift physical wires placement cells distinct temporary
      table selector target outside height).size = storedSize extra columns height := by
  unfold code compute phase storedSize
  rw [Circuit.circuit_seq_size, Registers.row_size, MaskControlled.controlled_size,
    List.length_ofFn]
  omega

variable (path : (code (services := services) regs lift physical wires placement cells distinct
  temporary table selector target outside height).Path)

lemma classicalCost_eq :
    classicalCost (code regs lift physical wires placement cells distinct temporary table
      selector target outside height) path = columns * (5 + 2 * passes extra) := by
  unfold code compute phase at path ⊢
  rw [classicalCost_seq, MaskControlled.controlled_classicalCost_zero, Nat.add_zero]
  unfold classicalCost
  rw [Registers.row_classical_weight, List.length_ofFn]

lemma pool_le :
    (code regs lift physical wires placement cells distinct temporary table selector target
      outside height).resourcePool path ≤ envelope extra services columns := by
  unfold code compute phase at path ⊢
  obtain ⟨computed, fixed⟩ := path
  change ResourcePool.ofList (_ ++ _) ≤ _
  rw [ResourcePool.ofList_append]
  have paid := regs.row_resourcePool (oracles := .empty) (services := services)
    (fun i => lift.liftWrite (workspaceBit cells i)) (lift.liftWrite temporary)
    (fun i => lift.liftInput (table i)) (List.ofFn id) computed
  rw [List.length_ofFn] at paid
  exact add_le_add paid.le
    (FixedPhaseRow.correction_pool_le physical wires placement (transportCells lift cells)
      (workspaceCells_transportCells_distinct lift cells distinct) selector target outside
      height fixed)

lemma quantumTime_le :
    (code regs lift physical wires placement cells distinct temporary table selector target
      outside height).quantumTime path ≤ 2 * height + 3 := by
  unfold code compute phase at path ⊢
  obtain ⟨computed, fixed⟩ := path
  rw [Circuit.quantumTime_seq, Registers.row_quantumTime, Nat.zero_add]
  exact MaskControlled.controlled_quantumTime physical wires placement (transportCells lift cells)
    (workspaceCells_transportCells_distinct lift cells distinct) selector target.bit outside
    height true fixed

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase
