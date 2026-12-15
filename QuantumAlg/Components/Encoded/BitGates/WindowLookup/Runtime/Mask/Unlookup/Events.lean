/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.OneHot.Count
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.PhaseRow.Events
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Unlookup.Resources.Envelope
import Lean.Elab.Tactic.Omega

/-! # Full event reuse through the fixed high and low restoration sequence -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {resultWidth lowWidth highRemaining : Nat}
  (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx (2 ^ lowWidth))
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes (2 ^ lowWidth))) (distinct : cells.Distinct)
  (measured : CInputRef ctx (.bits resultWidth)) (temporary : CWriteRef ctx .bit)
  (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) →
    CInputRef ctx (.unsignedWord resultWidth))

private lemma half_pool (top : Bool)
    (path : (half (services := services) frame physical sameWires placement cells distinct
      measured temporary table top).Path) :
    (half frame physical sameWires placement cells distinct measured temporary table
      top).resourcePool path ≤ RuntimeUnlookup.halfEnvelope services resultWidth lowWidth
        highRemaining := by
  have actual := frame.high.circuitAt_pool_le physical sameWires
    (leaf (services := services) frame physical sameWires placement cells distinct measured
      temporary table top) (RuntimeRow.rowEnvelope services resultWidth (2 ^ lowWidth))
    (fun label selected => FixedPhaseRow.pool_le physical sameWires placement cells distinct
      measured
      temporary (table top label) (frame.high.stack ⟨highRemaining, by omega⟩)
      frame.lowWord (frame.highStack_lowWord _) lowWidth selected)
    (SelectorTrie.full highRemaining) 0 (by omega) 0 (by omega) path
  unfold half SelectorFrame.circuit
  simpa only [SelectorTrie.full_forks, SelectorTrie.full_leaves, RuntimeUnlookup.halfEnvelope]
    using actual

private lemma phase_pool
    (path : (phase (services := services) frame physical sameWires placement cells distinct
      measured temporary table).Path) :
    (phase frame physical sameWires placement cells distinct measured temporary
      table).resourcePool path ≤ RuntimeUnlookup.phaseEnvelope services resultWidth lowWidth
        highRemaining := by
  unfold phase at path ⊢
  obtain ⟨first, lower, second, upper⟩ := path
  change ResourcePool.ofList (_ ++ (_ ++ (_ ++ _))) ≤ _
  simp only [ResourcePool.ofList_append]
  exact add_le_add le_rfl (add_le_add
    (half_pool frame physical sameWires placement cells distinct measured temporary table false
      lower)
    (add_le_add le_rfl (half_pool frame physical sameWires placement cells distinct measured
      temporary table true upper)))

/-- Exact original native unary gates and the fixed measured phase share the original envelope. -/
lemma restoration_pool_le
    (path : (restoration (services := services) frame physical sameWires placement cells distinct
      measured temporary table).Path) :
    (restoration frame physical sameWires placement cells distinct measured temporary
      table).resourcePool path ≤ RuntimeUnlookup.restorationEnvelope services resultWidth lowWidth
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
    · exact phase_pool frame physical sameWires placement cells distinct measured temporary table
        selected
    · apply AlgorithmGate.algorithmGate_unitaryCircuit_pool_le
      intro coordinate
      rw [unitaryOfEqualWires_cost, frame.low.uncomputeProgram_event_count]
      cases coordinate with
      | singleQubit => exact (frame.low.program_singleQubit_count physical .empty).le
      | cnot => exact (frame.low.program_cnot_count physical .empty).le
      | toffoli => exact (frame.low.program_toffoli_count physical .empty).le

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup
