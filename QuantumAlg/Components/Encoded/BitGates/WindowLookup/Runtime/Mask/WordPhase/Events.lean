/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Restoration
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Resources
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Events

/-! # Per-event accounting for the two high selectors and the unary pair -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase

open Execution ClassicalWorkspace Gate.ClassicalMask RuntimeParity.Word

noncomputable section

variable {extra : Nat} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {lowWidth highRemaining : Nat} {outer inner : RuntimeCtx .quantum}
  {services : ClassicalOracleModel} (regs : Registers extra inner) (lift : Transport outer inner)
  (frame : UnlookupFrame encoding (extra + 3) lowWidth highRemaining)
  (physical : QubitLayout encoding.width)
  (wires : physical.toQuantum.wires = inner.quantumLayout.wires)
  (placement : OwnedTarget inner (2 ^ lowWidth))
  (cells : Cells outer (copyShapes (2 ^ lowWidth))) (distinct : cells.Distinct)
  (temporary : CWriteRef outer .bit)
  (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) →
    CInputRef outer (.unsignedWord (extra + 3)))

def halfEnvelope (extra : Nat) (services : ClassicalOracleModel) (lowWidth highRemaining : Nat) :
    ResourcePool (Model .empty services) :=
  (2 ^ highRemaining - 1) • SelectorFrame.hybridForkEnvelope .empty BitWord.model services +
    2 ^ highRemaining • envelope extra services (2 ^ lowWidth)

def phaseEnvelope (extra : Nat) (services : ClassicalOracleModel) (lowWidth highRemaining : Nat) :
    ResourcePool (Model .empty services) :=
  let flip := ResourcePool.singleton (model := Model .empty services) (.gate .singleQubit)
  let selected := halfEnvelope extra services lowWidth highRemaining
  flip + (selected + (flip + selected))

def restorationEnvelope (extra : Nat) (services : ClassicalOracleModel)
    (lowWidth highRemaining : Nat) :
    ResourcePool (Model .empty services) :=
  let unary := RuntimeUnlookup.unaryEnvelope services lowWidth
  unary + (phaseEnvelope extra services lowWidth highRemaining + unary)

private lemma half_pool (top : Bool)
    (path : (half (services := services) regs lift frame physical wires placement cells
      distinct temporary table top).Path) :
    (half regs lift frame physical wires placement cells distinct temporary table
      top).resourcePool path ≤ halfEnvelope extra services lowWidth
        highRemaining := by
  have actual := frame.high.circuitAt_pool_le physical wires
    (leaf (services := services) regs lift frame physical wires placement cells
      distinct temporary table top) (envelope extra services (2 ^ lowWidth))
    (fun label selected => pool_le regs lift physical wires placement cells distinct
      temporary (table top label) (frame.high.stack ⟨highRemaining, by omega⟩)
      frame.lowWord (frame.highStack_lowWord _) lowWidth selected)
    (SelectorTrie.full highRemaining) 0 (by omega) 0 (by omega) path
  unfold half SelectorFrame.circuit
  simpa only [SelectorTrie.full_forks, SelectorTrie.full_leaves, halfEnvelope]
    using actual

private lemma phase_pool
    (path : (halves (services := services) regs lift frame physical wires placement cells
      distinct temporary table).Path) :
    (halves regs lift frame physical wires placement cells distinct temporary
      table).resourcePool path ≤ phaseEnvelope extra services lowWidth
        highRemaining := by
  unfold halves at path ⊢
  obtain ⟨first, lower, second, upper⟩ := path
  change ResourcePool.ofList (_ ++ (_ ++ (_ ++ _))) ≤ _
  simp only [ResourcePool.ofList_append]
  exact add_le_add le_rfl (add_le_add
    (half_pool regs lift frame physical wires placement cells distinct temporary table false
      lower)
    (add_le_add le_rfl (half_pool regs lift frame physical wires placement cells
      distinct temporary table true upper)))

/-- The operator envelope includes the native unary gates and both paid high selectors. -/
lemma restoration_pool_le
    (path : (restoration (services := services) regs lift frame physical wires placement cells
      distinct temporary table).Path) :
    (restoration regs lift frame physical wires placement cells distinct temporary
      table).resourcePool path ≤ restorationEnvelope extra services lowWidth
        highRemaining := by
  unfold restoration at path ⊢
  obtain ⟨prepare, selected, uncompute⟩ := path
  change ResourcePool.ofList (_ ++ (_ ++ _)) ≤ _
  simp only [ResourcePool.ofList_append]
  apply add_le_add
  · apply AlgorithmGate.algorithmGate_unitaryCircuit_pool_le
    intro coordinate
    rw [unitaryOfEqualWires_cost]
    cases coordinate with
    | singleQubit => exact (frame.low.program_singleQubit_count physical .empty).le
    | cnot => exact (frame.low.program_cnot_count physical .empty).le
    | toffoli => exact (frame.low.program_toffoli_count physical .empty).le
  · apply add_le_add
    · exact phase_pool regs lift frame physical wires placement cells distinct temporary table
        selected
    · apply AlgorithmGate.algorithmGate_unitaryCircuit_pool_le
      intro coordinate
      rw [unitaryOfEqualWires_cost, frame.low.uncomputeProgram_event_count]
      cases coordinate with
      | singleQubit => exact (frame.low.program_singleQubit_count physical .empty).le
      | cnot => exact (frame.low.program_cnot_count physical .empty).le
      | toffoli => exact (frame.low.program_toffoli_count physical .empty).le

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase
