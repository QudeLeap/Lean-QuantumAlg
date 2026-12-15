/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.PhaseRow.Budget
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.NativeEvents
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Row.Program

/-! # The fixed mask preserves the complete native row event envelope -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedPhaseRow

open Execution Execution.ClassicalWorkspace MaskParallel

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {resultWidth columns : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx columns)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes columns)) (distinct : cells.Distinct)
  (measured : CInputRef ctx (.bits resultWidth)) (temporary : CWriteRef ctx .bit)
  (table : Fin columns → CInputRef ctx (.unsignedWord resultWidth))
  (selector : EncodedBit encoding) (target : EncodedBit.Word encoding columns)
  (outside : ∀ index, selector.wire ≠ (target.bit index).wire) (height : Nat)

private lemma correction_pool_le
    (path : (MaskControlled.controlled (oracles := .empty) (services := services)
      physical sameWires placement cells distinct selector target.bit outside height true).Path) :
    (MaskControlled.controlled physical sameWires placement cells distinct selector target.bit
      outside height true).resourcePool path ≤
        AlgorithmGate.gateEnvelope BitWord.model services 2 (2 * columns - 1) 0 := by
  apply ResourcePool.le_iff_count.mpr
  intro focus
  let code := MaskControlled.controlled (oracles := .empty) (services := services)
    physical sameWires placement cells distinct selector target.bit outside height true
  have noOther (other : Resource.Event (MaskParallel.Model .empty services))
      (different : ∀ coordinate : AlgorithmGate.Coordinate, other ≠ .gate coordinate) :
      ResourcePool.count other (code.resourcePool path) = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro present
    have inTrace : other ∈ code.eventTrace path := present
    obtain ⟨coordinate, same⟩ := MaskControlled.controlled_onlyGates physical sameWires placement
      cells distinct selector target.bit outside height true path other inTrace
    exact different coordinate same
  cases focus with
  | gate coordinate =>
      rw [AlgorithmGate.count_gateEnvelope, ← gateCost_eq_count]
      have bound := MaskControlled.controlled_gateCost_le physical sameWires placement cells
        distinct selector target.bit outside height coordinate true path
      refine bound.trans ?_
      cases coordinate
      case toffoli | cnot =>
        simp only [MaskControlled.controlledGateLimit, reduceCtorEq, ↓reduceIte, and_false,
          Nat.add_zero, Std.le_refl]
      case singleQubit =>
        simp only [MaskControlled.controlledGateLimit, reduceCtorEq, ↓reduceIte, and_self,
          and_true, Nat.zero_add]
        split
        · exact Nat.le_refl _
        · exact Nat.zero_le _
  | oracle coordinate => cases coordinate
  | classicalQuery coordinate =>
      rw [noOther _ (fun _ same => by cases same)]
      exact Nat.zero_le _
  | classicalOperation coordinate =>
      rw [noOther _ (fun _ same => by cases same)]
      exact Nat.zero_le _
  | preparation dimension =>
      rw [noOther _ (fun _ same => by cases same)]
      exact Nat.zero_le _
  | measurement dimension =>
      rw [noOther _ (fun _ same => by cases same)]
      exact Nat.zero_le _

/-- The original parity circuit and new physical selector meet the same complete row allowance. -/
lemma pool_le
    (path : (code (oracles := .empty) (services := services) physical sameWires placement cells
      distinct measured temporary table selector target outside height).Path) :
    (code physical sameWires placement cells distinct measured temporary table selector target
      outside height).resourcePool path ≤ RuntimeRow.rowEnvelope services resultWidth columns := by
  unfold code at path ⊢
  obtain ⟨computed, fixed⟩ := path
  change ResourcePool.ofList (_ ++ _) ≤ _
  rw [ResourcePool.ofList_append]
  have actual := RuntimeRow.rowProgram_pool measured (Gate.ClassicalMask.workspaceBit cells)
    temporary table (List.ofFn id) computed
  rw [List.length_ofFn] at actual
  exact add_le_add actual.le
    (correction_pool_le physical sameWires placement cells distinct selector target outside height
      fixed)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedPhaseRow
