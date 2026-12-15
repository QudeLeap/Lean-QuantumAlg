/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.PhaseRow
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.GateCounts
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Row.Program

/-! # The fixed phase row retains the original paid parity and physical gate counts -/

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

/-- The paid classical parity part has no native quantum gates on any path. -/
lemma gateCost_le (focus : AlgorithmGate.Coordinate)
    (path : (code (oracles := .empty) (services := services) physical sameWires placement cells
      distinct measured temporary table selector target outside height).Path) :
    gateCost focus (code physical sameWires placement cells distinct measured temporary table
      selector target outside height) path ≤
        MaskControlled.controlledGateLimit columns focus true := by
  unfold code at path ⊢
  obtain ⟨computed, correction⟩ := path
  rw [gateCost_seq]
  dsimp only [Prod.fst, Prod.snd]
  have classical := RuntimeRow.rowProgram_gate_count focus measured
    (Gate.ClassicalMask.workspaceBit cells) temporary table (List.ofFn id) computed
  have zero : gateCost focus (compute (oracles := .empty) (services := services)
      cells measured temporary table) computed = 0 :=
    (gateCost_eq_count _ _ _).trans classical
  rw [zero, Nat.zero_add]
  exact MaskControlled.controlled_gateCost_le physical sameWires placement cells distinct selector
    target.bit outside height focus true correction

/-- The original native XOR fold is charged in every row, and selecting its result is free. -/
lemma classicalCost_le
    (path : (code (oracles := .empty) (services := services) physical sameWires placement cells
      distinct measured temporary table selector target outside height).Path) :
    RuntimeTable.classicalCost (code physical sameWires placement cells distinct measured temporary
      table selector target outside height) path ≤ columns * (2 * resultWidth + 1) := by
  unfold code at path ⊢
  obtain ⟨computed, correction⟩ := path
  rw [classicalCost_seq]
  dsimp only [Prod.fst, Prod.snd]
  rw [MaskControlled.controlled_classicalCost_zero, Nat.add_zero]
  have bound := RuntimeRow.rowProgram_classical_weight_le measured
    (Gate.ClassicalMask.workspaceBit cells) temporary table (List.ofFn id) computed
  rw [List.length_ofFn] at bound
  exact bound

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedPhaseRow
